module
public import AuthzProof.FieldPaths

/-! §4.2. A legal path occupies 1–4096 bytes and contains 1–32
    components. A trailing separator introduces an empty component. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

abbrev Segments := Vec PathPart

def Piece (bs : PathBytes) (i j : Nat) (part : Option PathPart) : Prop :=
  BeforeDot bs i j ∧
    (if j = i then part = none else PathComponent ((bs.drop i).take (j-i)) part)

inductive PathTail (bs : PathBytes) : Nat → List PathPart → Option Segments → Prop
  | bad {i j acc} : Piece bs i j none → PathTail bs i acc none
  | long {i j acc p} : Piece bs i j (some p) → 32 < acc.length + 1 → PathTail bs i acc none
  | last {i j acc p} {out : Segments} : Piece bs i j (some p) → acc.length + 1 ≤ 32 →
      j = bs.length → out.val = acc ++ [p] → PathTail bs i acc (some out)
  | next {i j acc p out} : Piece bs i j (some p) → acc.length + 1 ≤ 32 →
      j < bs.length → PathTail bs (j+1) (acc ++ [p]) out → PathTail bs i acc out

def FieldPath (path : Str) :=
  Pick (path.bytes.val = [] ∨ 4096 < path.bytes.val.length)
    (· = (none : Option Segments)) (PathTail path.bytes.val 0 [])

private theorem Piece.unique {bs i j k a b} (one : Piece bs i j a) (two : Piece bs i k b) :
    j = k ∧ a = b := by
  cases one.1.unique two.1
  refine ⟨rfl,?_⟩
  have x := one.2
  have y := two.2
  split at x <;> rename_i e
  · rw [ite_eq_left e] at y;exact x.trans y.symm
  rw [ite_eq_right e] at y
  have closed {name many v w} (h : ReadPart name many v) (g : ReadPart name many w) : v = w := by
    rcases h with ⟨ok,u,hu,rfl⟩ | ⟨bad,rfl⟩ <;> rcases g with ⟨yes,t,ht,rfl⟩ | ⟨no,rfl⟩
    · rw [NameParse.str_ext (hu.trans ht.symm)]
    · contradiction
    · contradiction
    · rfl
  rcases x with ⟨ok,h⟩ | ⟨bad,h⟩ <;> rcases y with ⟨yes,g⟩ | ⟨no,g⟩ <;>
    first | exact closed h g | contradiction

theorem PathTail.unique {bs i acc a b} (one : PathTail bs i acc a) (two : PathTail bs i acc b) :
    a = b := by
  induction one generalizing b with
  | bad piece | long piece _ | last piece _ _ _ | next piece _ _ _ _ =>
    cases two with
    | bad other | long other _ | last other _ _ _ | next other _ _ _ =>
      obtain ⟨rfl,eq⟩ := piece.unique other
      cases eq
      all_goals first
      | rfl
      | omega
      | apply congrArg some;apply Slice.val_inj;solve_by_elim [Eq.trans,Eq.symm]
      | solve_by_elim

theorem PathTail.bound {bs i acc out} (h : PathTail bs i acc (some out)) : out.val.length ≤ 32 := by
  generalize eq : some out = result at h
  induction h with
  | bad | long => cases eq
  | last _ cap _ len => cases eq;simp [len,cap]
  | next _ _ _ _ ih => exact ih eq

private abbrev splitBody (bytes : Slice Std.U8) (p : Segments × Std.Usize × Bool) :=
  descriptor.register.split_field_path_loop.body bytes p.1 p.2.1 p.2.2

private theorem split_run (bytes : Slice Std.U8) (fuel : Nat) (acc : Segments) (i : Std.Usize)
    (le : i.val ≤ bytes.val.length) (size : acc.val.length ≤ 32)
    (budget : bytes.val.length-i.val+2 ≤ fuel) :
    ∃ out, iterate (splitBody bytes) fuel (acc,i,false) = .ok out ∧ PathTail bytes.val i.val acc.val out := by
  induction fuel generalizing acc i with
  | zero => omega
  | succ n ih =>
    obtain ⟨j,dot,spec⟩ := dot_gives bytes i le
    have lo := spec.1
    have hi := spec.2.1
    by_cases empty : j = i
    · subst j
      have stop : splitBody bytes (acc,i,false) = .ok (.done none) := by
        simp [splitBody,descriptor.register.split_field_path_loop.body,dot]
      exact ⟨_,iterate_done stop,.bad ⟨spec,by simp⟩⟩
    have ne : j.val ≠ i.val := mt UScalar.val_inj empty
    obtain ⟨_,tail,cut,_,suffix⟩ := split_bytes bytes i le
    let width : Std.Usize := ⟨j.val-i.val,Nat.lt_of_le_of_lt (Nat.sub_le ..) j.bound⟩
    have diff : j - i = Result.ok width := UScalar.sub_of_le _ _ lo
    obtain ⟨part,_,cut',prefixEq,_⟩ := split_bytes tail width
      (by rw [suffix,List.length_drop];dsimp [width];omega)
    obtain ⟨p,_,parse,rfl,law⟩ := part_gives part
    have piece : Piece bytes.val i.val j.val p := by
      refine ⟨spec,?_⟩
      rw [ite_eq_right ne,← suffix]
      rw [prefixEq] at law
      exact (law _).mpr rfl
    cases p with
    | none =>
      have stop : splitBody bytes (acc,i,false) = .ok (.done none) := by
        simp [splitBody,descriptor.register.split_field_path_loop.body,dot,empty,cut,diff,cut',parse]
      exact ⟨_,iterate_done stop,.bad piece⟩
    | some p =>
      have max : 33 < UScalarTy.Usize.size := by decide
      let v : Segments := ⟨acc.val ++ [p],by simp;omega⟩
      have push : alloc.vec.Vec.push acc p = .ok v := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
      have test : alloc.vec.Vec.len v > (⟨32,by decide⟩ : Std.Usize) ↔ 32 < acc.val.length+1 := by
        exact ShapeBound.below.trans (by simp [v])
      by_cases long : 32 < acc.val.length + 1
      · have stop : splitBody bytes (acc,i,false) = .ok (.done none) := by
          simp [splitBody,descriptor.register.split_field_path_loop.body,dot,empty,cut,diff,cut',parse,push,
            test.mpr long]
        exact ⟨_,iterate_done stop,.long piece long⟩
      have fit := Nat.le_of_not_gt long
      by_cases last : j = bytes.len
      · have go : splitBody bytes (acc,i,false) = .ok (.cont (v,i,true)) := by
          simp only [splitBody,descriptor.register.split_field_path_loop.body,Bool.false_eq_true,ite_false,
            dot,bind_ok,ite_eq_right empty,cut,diff,cut',parse,push,ite_eq_right (mt test.mp long),
            ite_eq_left last]
        have done : splitBody bytes (v,i,true) = .ok (.done (some v)) := rfl
        cases n with
        | zero => omega
        | succ n => exact ⟨_,(iterate_step go).trans (iterate_done done),
            .last piece fit (by rw [last,Slice.len_val]) rfl⟩
      have lt : j.val < bytes.val.length := Nat.lt_of_le_of_ne hi
        (fun eq => last (UScalar.val_inj (eq.trans bytes.len_val.symm)))
      let k : Std.Usize := ⟨j.val+1,Nat.lt_of_le_of_lt lt bytes.bound⟩
      have go : splitBody bytes (acc,i,false) = .ok (.cont (v,k,false)) := by
        simp only [splitBody,descriptor.register.split_field_path_loop.body,Bool.false_eq_true,ite_false,
          dot,bind_ok,ite_eq_right empty,cut,diff,cut',parse,push,ite_eq_right (mt test.mp long),
          ite_eq_right last,advance_known j k rfl]
      obtain ⟨out,run,read⟩ := ih v k lt (by simp [v,fit]) (by dsimp [k];omega)
      exact ⟨out,(iterate_step go).trans run,.next piece fit lt read⟩

theorem path_gives (path : Str) :
    Gives Eq (descriptor.register.split_field_path path) (FieldPath path) := by
  unfold descriptor.register.split_field_path FieldPath
  refine known rfl (known rfl ?_)
  by_cases empty : path.bytes.val = []
  · rw [pick_true (.inl empty)]
    exact becomes (ite_eq_left (by simp [empty])) (ret rfl)
  refine becomes (ite_eq_right (by simp [empty])) ?_
  have test : path.bytes.len > (⟨4096,by decide⟩ : Std.Usize) ↔ 4096 < path.bytes.val.length :=
    ShapeBound.below
  by_cases big : 4096 < path.bytes.val.length
  · rw [pick_true (.inr big)]
    exact becomes (ite_eq_left (test.mpr big)) (ret rfl)
  rw [pick_false (not_or.mpr ⟨empty,big⟩)]
  refine becomes (ite_eq_right (mt test.mp big)) ?_
  apply Gives.of_total _ (fun _ _ => PathTail.unique)
  have cap : 4098 < UScalarTy.Usize.size := by decide
  exact split_run path.bytes UScalarTy.Usize.size (alloc.vec.Vec.new _) ⟨0,by decide⟩
    (Nat.zero_le _) (by simp) (by change _ - 0 + 2 ≤ _;omega)

theorem path_bound {t parts} (h : FieldPath t (some parts)) : parts.val.length ≤ 32 := by
  rcases h with ⟨_,bad⟩ | ⟨_,read⟩
  · cases bad
  exact read.bound

#print axioms path_gives
end AuthzProof.SchemaRules
