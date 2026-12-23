module
public import AuthzProof.RequestSegments
public import AuthzProof.GuardReads
public import AuthzProof.ObserveRead

/-! AIP-127 route and field syntax. The template's verb suffix and
    protobuf field components have different initial alphabets. -/
@[expose] public section
open Aeneas.Bounded authz request.gateway
namespace AuthzProof.Transcoding
open SchemaRules Grants

abbrev Bytes := Slice Std.U8
abbrev ScanByte := Std.Usize → Result (ControlFlow Std.Usize Bool)

theorem every_byte (bs : Bytes) (P : Std.U8 → Prop) (body : ScanByte)
    (endAt : ∀ i, i.val = bs.val.length → body i = .ok (.done true))
    (step : ∀ i (j : Std.Usize) x, bs.val[i.val]? = some x → j.val = i.val + 1 →
      (P x ∧ body i = .ok (.cont j)) ∨ (¬ P x ∧ body i = .ok (.done false)))
    (start : Std.Usize) (inside : start.val ≤ bs.val.length) :
    Tests (loop body start) (∀ x ∈ bs.val.drop start.val, P x) := by
  suffices aux : ∀ xs (i : Std.Usize) (fuel : Nat), i.val + xs.length = bs.val.length →
      bs.val.drop i.val = xs → xs.length < fuel →
      Tests (iterate body fuel i) (∀ x ∈ xs, P x) by
    exact aux _ start _ (by simp [inside]) rfl (by
      change _ < UScalarTy.Usize.size - start.val
      rw [List.length_drop];have := bs.bound;omega)
  intro xs
  induction xs with
  | nil =>
    intro i fuel len _ room
    cases fuel with
    | zero => omega
    | succ _ => exact ⟨_,iterate_done (endAt i len),by simp⟩
  | cons x xs ih =>
    intro i fuel len eq room
    rw [List.length_cons] at len room
    have lt : i.val < bs.val.length := by omega
    rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at eq
    have atX : bs.val[i.val]? = some x := by rw [List.getElem?_eq_getElem lt,eq.1]
    let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt bs.bound⟩
    cases fuel with
    | zero => omega
    | succ fuel =>
      rcases step i j x atX rfl with ⟨good,next⟩ | ⟨bad,stop⟩
      · rw [iterate_step next]
        exact (ih j fuel (by dsimp [j];omega) eq.2 (by omega)).same (by simp [good])
      exact ⟨_,iterate_done stop,by simp [bad]⟩

def Lower (b : Std.U8) := 97 ≤ b.val ∧ b.val ≤ 122
def Upper (b : Std.U8) := 65 ≤ b.val ∧ b.val ≤ 90
def Letter (b : Std.U8) := Lower b ∨ Upper b
def Digit (b : Std.U8) := 48 ≤ b.val ∧ b.val ≤ 57
def AlphaNum (b : Std.U8) := Letter b ∨ Digit b
def BodyChar (upper : Bool) (b : Std.U8) :=
  Lower b ∨ (upper = true ∧ Upper b) ∨ Digit b ∨ b.val = 95

def Component : List Std.U8 → Prop
  | [] => False
  | first::rest => Lower first ∧ ∀ b ∈ rest, BodyChar true b

def Suffix : List Std.U8 → Prop
  | [] => True
  | first::rest => Letter first ∧ ∀ b ∈ rest, AlphaNum b

def LiteralChar (b : Std.U8) := b.val ≠ 123 ∧ b.val ≠ 125 ∧ b.val ≠ 63 ∧ b.val ≠ 35 ∧ b.val ≠ 42
def Literal (xs : List Std.U8) := xs ≠ [] ∧ ∀ b ∈ xs, LiteralChar b

set_option maxHeartbeats 600000 in
theorem alnum_under (x : Std.U8) (upper : Bool) :
    Tests (is_alnum_under x upper) (BodyChar upper x) := by
  unfold is_alnum_under BodyChar
  cases upper <;>
    simp only [Tests,Lower,Upper,Digit,Primitives.uscalar_le_iff,Primitives.uscalar_eq_iff,ite_true,
      Bool.false_eq_true,ite_false,true_and,false_and,false_or] <;>
    repeat' first | simp only [bind_ok,ite_true,Bool.false_eq_true,ite_false] | split
  all_goals simp_all <;> omega

set_option hygiene false in
macro "end_byte" b:ident : tactic => `(tactic| (
  intro i last
  have stop : ¬ i < bs.len := mt ShapeBound.below.mp (Nat.not_lt.mpr (Nat.le_of_eq last.symm))
  unfold $b:ident
  simp only [stop,ite_false]))

set_option hygiene false in
macro "read_byte" b:ident : tactic => `(tactic| (
  intro i j x atX inc
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp atX
  have test : i < bs.len := ShapeBound.below.mpr lt
  unfold $b:ident
  simp only [test,ite_true,Slice.index_usize_of_lt _ _ lt,eq,advance_known i j inc,bind_ok]))

theorem literal (bs : Bytes) : Tests (literal_part bs) (Literal bs.val) := by
  rw [literal_part,Primitives.slice_is_empty_exact,bind_ok]
  by_cases empty : bs.val = []
  · exact ⟨false,by simp [empty],by simp [Literal,empty]⟩
  rw [ite_eq_right (mt decide_eq_true_iff.mp empty)]
  refine (every_byte bs LiteralChar (literal_part_loop.body bs) ?_ ?_ ⟨0,by decide⟩
    (Nat.zero_le _)).same (by simp [Literal,empty])
  · end_byte literal_part_loop.body
  read_byte literal_part_loop.body
  split <;> simp_all [LiteralChar]
  rename_i a b c d e
  exact ⟨fun eq => a (by decide) (UScalar.val_inj eq),fun eq => b (by decide) (UScalar.val_inj eq),
    fun eq => c (by decide) (UScalar.val_inj eq),fun eq => d (by decide) (UScalar.val_inj eq),
    fun eq => e (by decide) (UScalar.val_inj eq)⟩

theorem component (bs : Bytes) : Tests (request.gateway.component bs true) (Component bs.val) := by
  rw [request.gateway.component,Primitives.slice_is_empty_exact,bind_ok]
  cases eq : bs.val with
  | nil => exact ⟨false,rfl,by simp [Component]⟩
  | cons first rest =>
    let zero : Std.Usize := ⟨0,by decide⟩
    have lt : zero.val < bs.val.length := by simp [zero,eq]
    have firstAt : Slice.index_usize bs zero = .ok first :=
      Slice.index_usize_eq_ok_iff.mpr (List.getElem?_eq_some_iff.mp (by rw [eq];rfl))
    obtain ⟨b,run,iff⟩ := every_byte bs (BodyChar true) (component_loop.body bs true)
      (by end_byte component_loop.body)
      (by
        read_byte component_loop.body
        obtain ⟨b,run,iff⟩ := alnum_under x true
        cases b <;> simp [run,← iff]) ⟨1,by decide⟩ lt
    change component_loop bs true ⟨1,by decide⟩ = .ok b at run
    change b = true ↔ ∀ x ∈ bs.val.drop 1, BodyChar true x at iff
    rw [eq,List.drop_succ_cons,List.drop_zero] at iff
    dsimp [zero] at firstAt
    simp only [List.cons_ne_nil,decide_false,Bool.false_eq_true,ite_false,
      firstAt,bind_ok,Primitives.uscalar_le_iff,run,Component,Lower,← iff]
    repeat' split
    all_goals simp_all [Tests] <;> omega

set_option maxHeartbeats 900000 in
theorem suffix (bs : Bytes) : Tests (camel_suffix bs) (Suffix bs.val) := by
  rw [camel_suffix,Primitives.slice_is_empty_exact,bind_ok]
  cases eq : bs.val with
  | nil => exact ⟨true,rfl,by simp [Suffix]⟩
  | cons first rest =>
    have lt : 0 < bs.val.length := by simp [eq]
    have firstAt : Slice.index_usize bs ⟨0,by decide⟩ = .ok first :=
      Slice.index_usize_eq_ok_iff.mpr (List.getElem?_eq_some_iff.mp (by rw [eq];rfl))
    obtain ⟨b,run,iff⟩ := every_byte bs AlphaNum (camel_suffix_loop.body bs)
      (by end_byte camel_suffix_loop.body)
      (by
        read_byte camel_suffix_loop.body
        simp only [AlphaNum,Letter,Lower,Upper,Digit,Primitives.uscalar_le_iff]
        repeat' split
        all_goals simp_all <;> omega) ⟨1,by decide⟩ lt
    change camel_suffix_loop bs ⟨1,by decide⟩ = .ok b at run
    change b = true ↔ ∀ x ∈ bs.val.drop 1, AlphaNum x at iff
    rw [eq,List.drop_succ_cons,List.drop_zero] at iff
    simp only [Tests,List.cons_ne_nil,decide_false,Bool.false_eq_true,ite_false,
      firstAt,bind_ok,Primitives.uscalar_le_iff,run,Suffix,Letter,Upper,Lower,← iff]
    repeat' split
    all_goals simp_all <;> omega

#print axioms component
#print axioms literal
#print axioms suffix
end AuthzProof.Transcoding
