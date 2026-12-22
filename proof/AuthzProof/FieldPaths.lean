module
public import AuthzProof.Containers

/-! §4.2. Dot-separated field paths have nonempty protobuf identifiers.
    Each component may carry one trailing `[]`. Syntax is independent of
    lookup and of the later check on the number of repeated fields. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

abbrev PathPart := descriptor.register.FieldPathSegment
abbrev PathBytes := List Std.U8

def BeforeDot (bs : PathBytes) (start stop : Nat) : Prop :=
  start ≤ stop ∧ stop ≤ bs.length ∧
  (stop = bs.length ∨ bs[stop]? = some ⟨46,by decide⟩) ∧
  ∀ k, start ≤ k → k < stop → bs[k]? ≠ some ⟨46,by decide⟩

theorem BeforeDot.unique {bs i j k} (a : BeforeDot bs i j) (b : BeforeDot bs i k) : j = k := by
  rcases Nat.lt_trichotomy j k with lt | eq | gt
  · exact (b.2.2.2 j a.1 lt (a.2.2.1.resolve_left (by have := b.2.1;omega))).elim
  · exact eq
  · exact (a.2.2.2 k b.1 gt (b.2.2.1.resolve_left (by have := a.2.1;omega))).elim

theorem dot_gives (bs : Slice Std.U8) (start : Std.Usize) (le : start.val ≤ bs.val.length) :
    ∃ j, descriptor.register.find_dot bs start = .ok j ∧ BeforeDot bs.val start.val j.val := by
  let body := descriptor.register.find_dot_loop.body bs
  suffices aux : ∀ n (i : Std.Usize), i.val + n = UScalarTy.Usize.size → i.val ≤ bs.val.length →
      ∃ j, iterate body n i = .ok j ∧ BeforeDot bs.val i.val j.val from
    aux (LoopBound.steps start) start (by
      change start.val + (UScalarTy.Usize.size - start.val) = _; have := start.bound;omega) le
  intro n
  induction n with
  | zero => intro i budget _;have := i.bound;omega
  | succ n ih =>
    intro i budget inside
    by_cases lt : i.val < bs.val.length
    · have more : i < bs.len := ShapeBound.below.mpr lt
      by_cases hit : bs.val[i.val] = ⟨46,by decide⟩
      · have run : body i = .ok (.done i) := by
          simp [body,descriptor.register.find_dot_loop.body,more,Slice.index_usize_of_lt bs i lt,hit]
        exact ⟨i,iterate_done run,Nat.le_refl _,inside,
          .inr (by rw [List.getElem?_eq_getElem lt,hit]),fun k h klt => by omega⟩
      let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt bs.bound⟩
      have go : body i = .ok (.cont j) := by
        simp [body,descriptor.register.find_dot_loop.body,more,Slice.index_usize_of_lt bs i lt,
          hit,advance_known i j rfl]
      obtain ⟨k,run,lo,hi,dot,first⟩ := ih j (by dsimp [j];omega) lt
      refine ⟨k,(iterate_step go).trans run,Nat.le_of_succ_le lo,hi,dot,?_⟩
      intro x l h
      by_cases eq : x = i.val
      · rw [eq,List.getElem?_eq_getElem lt];exact mt Option.some.inj hit
      exact first x (by dsimp [j];omega) h
    have stop : ¬ i < bs.len := mt ShapeBound.below.mp lt
    have run : body i = .ok (.done bs.len) := by simp [body,descriptor.register.find_dot_loop.body,stop]
    refine ⟨_,iterate_done run,?_⟩
    rw [Slice.len_val]
    exact ⟨inside,Nat.le_refl _,.inl rfl,fun _ _ _ => by omega⟩

theorem split_bytes (bytes : Slice Std.U8) (n : Std.Usize) (le : n.val ≤ bytes.val.length) :
    ∃ a b, core.slice.Slice.split_at bytes n = .ok (a,b) ∧
      a.val = bytes.val.take n.val ∧ b.val = bytes.val.drop n.val := by
  rw [core.slice.Slice.split_at,dite_eq_left (by simpa using le)]
  exact ⟨_,_,rfl,rfl,suffix_eq_drop ..⟩

def Marked (bs : PathBytes) := 2 ≤ bs.length ∧ Brackets bs (bs.length - 2)

def ReadPart (name : PathBytes) (many : Bool) : Option PathPart → Prop :=
  Pick (Utf8Valid name ∧ Symbol.Component name)
    (fun o => ∃ id : Str, id.bytes.val = name ∧ o = some ⟨id,many⟩) (· = none)

def PathComponent (bs : PathBytes) :=
  Pick (Marked bs) (ReadPart (bs.take (bs.length-2)) true) (ReadPart bs false)

private theorem part_name (part : Slice Std.U8) (width : Std.Usize) (many : Bool)
    (fits : width.val ≤ part.val.length) :
    Gives Eq (do
      let (nameBytes,_) ← core.slice.Slice.split_at part width
      let r ← core.str.converts.from_utf8 nameBytes
      match r with
      | .Ok name => do
        let b ← descriptor.schema.identifier name false
        if b then do
          let id ← alloc.string.String.from_str name
          Result.ok (some (⟨id,many⟩ : PathPart))
        else Result.ok none
      | .Err _ => Result.ok none) (ReadPart (part.val.take width.val) many) := by
  obtain ⟨left,_,split,eq,_⟩ := split_bytes part width fits
  rw [← eq]
  unfold ReadPart
  refine known split ?_
  rcases core.str.converts.from_utf8_spec left with ⟨ok,utf⟩ | ⟨e,err,_⟩
  · obtain ⟨_,run,spec⟩ := Symbol.identifier ⟨left⟩ false
    have correct := spec.trans (Symbol.identifier_local _)
    refine known ok (known run (pick_iff (correct.trans (and_iff_right utf).symm)
      (fun _ => ?_) (fun _ => ret rfl)))
    have only (id : Str) : id.bytes.val = left.val ↔ id = ⟨left⟩ := text_ext.symm
    conv => arg 3;ext;simp only [only,exists_eq_left]
    exact ret rfl
  · have invalid : ¬ Utf8Valid left.val := by
      intro h
      have ok := (StringBytes.success left ⟨left⟩).mpr ⟨h,rfl⟩
      rw [err] at ok;cases ok
    rw [pick_false (fun p => invalid p.1)]
    exact known err (ret rfl)

theorem part_gives (part : Slice Std.U8) :
    Gives Eq (descriptor.register.parse_path_part part) (PathComponent part.val) := by
  let n := part.len
  have len : n.val = part.val.length := part.len_val
  have plain := part_name part n false (Nat.le_of_eq len)
  rw [len,List.take_length] at plain
  unfold descriptor.register.parse_path_part PathComponent
  by_cases fits : n ≥ (⟨2,by decide⟩ : Std.Usize)
  case neg =>
    have lt : ¬ 2 ≤ n.val := fits
    rw [pick_false (fun h => lt (len ▸ h.1)),ite_eq_right fits]
    exact plain
  have ge : 2 ≤ n.val := fits
  let i : Std.Usize := ⟨n.val-2,Nat.lt_of_le_of_lt (Nat.sub_le ..) n.bound⟩
  let j : Std.Usize := ⟨n.val-1,Nat.lt_of_le_of_lt (Nat.sub_le ..) n.bound⟩
  have lt : i.val < part.val.length := by dsimp [i];omega
  have last : j.val < part.val.length := by dsimp [j];omega
  have marked : Marked part.val ↔
      part.val[i.val] = ⟨91,by decide⟩ ∧ part.val[j.val] = ⟨93,by decide⟩ := by
    unfold Marked Brackets
    rw [and_iff_right (by omega),show part.val.length - 2 = i.val by dsimp [i];omega,
      show i.val + 1 = j.val by dsimp [i,j];omega,List.getElem?_eq_getElem lt,
      List.getElem?_eq_getElem last,Option.some.injEq,Option.some.injEq]
  have two : n - (⟨2,by decide⟩ : Std.Usize) = Result.ok i := UScalar.sub_of_le _ _ ge
  have one : n - (⟨1,by decide⟩ : Std.Usize) = Result.ok j :=
    UScalar.sub_of_le _ _ (by change 1 ≤ n.val;omega)
  rw [ite_eq_left fits]
  refine known two (known (Slice.index_usize_of_lt part i lt) ?_)
  by_cases left : part.val[i.val] = ⟨91,by decide⟩
  case neg =>
    rw [pick_false (fun h => left (marked.mp h).1),ite_eq_right left]
    exact plain
  refine becomes (ite_eq_left left) (known one (known (Slice.index_usize_of_lt part j last) ?_))
  refine pick_iff (marked.trans (and_iff_right left)).symm (fun _ => ?_) (fun _ => plain)
  have withSuffix := part_name part i true (Nat.le_of_lt lt)
  rw [show i.val = part.val.length-2 by dsimp [i];omega] at withSuffix
  exact withSuffix

#print axioms dot_gives
#print axioms part_gives
end AuthzProof.SchemaRules
