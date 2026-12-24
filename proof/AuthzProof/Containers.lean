module
public import AuthzProof.ShapeWriter

/-! §4.2 target binding. The first `[]` selects the field whose elements
    the binding expands. This scan does not repair malformed paths: the
    path grammar rejects `names.[]` rather than deleting the dot. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def Brackets (bs : List Std.U8) (i : Nat) : Prop :=
  bs[i]? = some ⟨91,by decide⟩ ∧ bs[i+1]? = some ⟨93,by decide⟩

def ContainerAt (bs : List Std.U8) (start : Nat) : Option Str → Prop
  | none => ∀ i ≥ start, ¬ Brackets bs i
  | some t => ∃ j ≥ start, Brackets bs j ∧ (∀ i ≥ start, i < j → ¬ Brackets bs i) ∧
      t.bytes.val = bs.take j

theorem ascii_split (s : Str) (i : Std.Usize) {b : Std.U8}
    (atByte : s.bytes.val[i.val]? = some b) (ascii : b.val < 128) :
    ∃ left right, core.str.Str.split_at s i = .ok (left,right) ∧
      left.bytes.val = s.bytes.val.take i.val ∧ right.bytes.val = s.bytes.val.drop i.val := by
  have lt := (List.getElem?_eq_some_iff.mp atByte).1
  unfold core.str.Str.split_at core.slice.Slice.split_at
  rw [dite_eq_left (by simpa using Nat.le_of_lt lt)]
  simp only [Slice.window_val,Slice.rest_val,List.head?_drop,atByte]
  have bound : Utf8.cont b = false := by simp [Utf8.cont,Nat.not_le_of_gt ascii]
  simp [bound]
  exact ⟨_,_,⟨rfl,rfl⟩,rfl,by simp⟩

private theorem container_step {bs i} (miss : ¬ Brackets bs i) (t : Option Str) :
    ContainerAt bs i t ↔ ContainerAt bs (i+1) t := by
  cases t with
  | none =>
    exact ⟨fun h j le => h j (by omega),fun h j le =>
      if e : j = i then e.symm ▸ miss else h j (by omega)⟩
  | some t =>
    constructor
    · rintro ⟨j,le,hit,first,eq⟩
      have ne : j ≠ i := fun e => miss (e ▸ hit)
      exact ⟨j,by omega,hit,fun k l => first k (by omega),eq⟩
    rintro ⟨j,le,hit,first,eq⟩
    exact ⟨j,by omega,hit,fun k l lt => if e : k = i then e.symm ▸ miss else first k (by omega) lt,eq⟩

theorem container_gives (path : Str) :
    Gives Eq (descriptor.repeated_container path) (ContainerAt path.bytes.val 0) := by
  let bytes := path.bytes
  let body := descriptor.repeated_container_loop.body path bytes
  suffices aux : ∀ (fuel : Nat) (i : Std.Usize), i.val+fuel = UScalarTy.Usize.size →
      (i.val = 0 ∨ i.val < bytes.val.length) →
      Gives Eq (iterate body fuel i) (ContainerAt bytes.val i.val) by
    have start (i : Std.Usize) (zero : i.val = 0) :
        Gives Eq (descriptor.repeated_container_loop path bytes i) (ContainerAt bytes.val i.val) :=
      aux (LoopBound.steps i) i (by change i.val + (UScalarTy.Usize.size-i.val) = _;omega) (.inl zero)
    exact known rfl (start ⟨0,by decide⟩ rfl)
  intro fuel
  induction fuel with
  | zero => intro i budget _;have := i.bound;omega
  | succ n ih =>
    intro i budget inside
    have bound := bytes.bound
    have : 1 < UScalarTy.Usize.size := by decide
    let j : Std.Usize := ⟨i.val+1,by omega⟩
    have next := advance_known i j rfl
    by_cases fits : i.val+1 < bytes.val.length
    · have more : j < bytes.len := ShapeBound.below.mpr fits
      have lt : i.val < bytes.val.length := by omega
      by_cases hit : Brackets bytes.val i.val
      · obtain ⟨left,right,split,head,_⟩ := ascii_split path i hit.1 (by decide)
        have run : body i = .ok (.done (some left)) := by
          have one := (List.getElem?_eq_some_iff.mp hit.1).2
          have two := (List.getElem?_eq_some_iff.mp hit.2).2
          simp only [body,descriptor.repeated_container_loop.body,next,bind_ok,more,ite_true,
            Slice.index_usize_of_lt bytes i lt,one,Slice.index_usize_of_lt bytes j fits,
            show bytes.val[j.val] = ⟨93,by decide⟩ from two,split]
          rfl
        refine ⟨_,_,iterate_done run,rfl,fun t => ⟨?_,fun h => h ▸ ⟨_,Nat.le_refl _,hit,
          fun k l u => by omega,head⟩⟩⟩
        cases t with
        | none => exact fun h => (h _ (Nat.le_refl _) hit).elim
        | some t =>
          rintro ⟨k,le,_,first,eq⟩
          have same : k = i.val := by
            by_cases ne : k = i.val
            · exact ne
            exact (first i.val (Nat.le_refl _) (by omega) hit).elim
          rw [same] at eq
          exact congrArg some (NameParse.str_ext (eq.trans head.symm))
      have run : body i = .ok (.cont j) := by
        simp only [Brackets,List.getElem?_eq_getElem lt,List.getElem?_eq_getElem fits,
          Option.some.injEq] at hit
        simp only [body,descriptor.repeated_container_loop.body,next,bind_ok,more,ite_true,
          Slice.index_usize_of_lt bytes i lt,Slice.index_usize_of_lt bytes j fits]
        split
        · rename_i one
          rw [ite_eq_right (fun two => hit ⟨one,two⟩)]
        · rfl
      rw [iterate_step run]
      exact (ih j (by dsimp [j];omega) (.inr fits)).same (container_step hit)
    have stop : ¬ j < bytes.len := mt ShapeBound.below.mp fits
    have done : body i = .ok (.done none) := by
      simp [body,descriptor.repeated_container_loop.body,next,stop]
    have no : ∀ k ≥ i.val, ¬ Brackets bytes.val k := by
      intro k hk pair
      have := (List.getElem?_eq_some_iff.mp pair.2).1;omega
    refine ⟨_,_,iterate_done done,rfl,fun t => ⟨?_,fun h => h ▸ no⟩⟩
    cases t with
    | none => exact fun _ => rfl
    | some t => exact fun ⟨k,le,hit,_⟩ => (no k le hit).elim

def TargetPath : descriptor.Target → Option Str
  | .Root => none
  | .Parent p | .ParentOf p | .Resource p => some p

theorem target_path (target : descriptor.Target) : descriptor.Target.path target = .ok (TargetPath target) := by
  cases target <;> rfl

def ContainerName (b : descriptor.Binding) (id : Str) : Prop :=
  match TargetPath b.target with
  | none => id = pb%"requests"
  | some p => ∃ part, ContainerAt p.bytes.val 0 part ∧ id = part.getD pb%"requests"

theorem binding_container (b : descriptor.Binding) :
    Gives Eq (descriptor.Binding.container b) (ContainerName b) := by
  simp only [descriptor.Binding.container,target_path,bind_ok]
  unfold ContainerName
  cases TargetPath b.target with
  | none => exact ret rfl
  | some p =>
    exact known rfl (bind_fact (container_gives p) fun part _ => by cases part <;> exact ret rfl)

def IncludeBinding (v : Vec Str) (b : descriptor.Binding) (w : Vec Str) :=
  if b.per_item then ∃ name, ContainerName b name ∧ InsertName v name (.Ok w)
  else w = v

def ContainerRows (xs : List descriptor.Requirement) (v mid : Vec Str) :=
  Goes (fun acc (r : descriptor.Requirement) o =>
    ∃ next, IncludeBinding acc r.binding next ∧ o = core.result.Result.Ok next)
    (fun acc o => o = core.result.Result.Ok acc) v xs (core.result.Result.Ok mid : Ans (Vec Str))

def Containers (m : descriptor.Method) (w : Vec Str) : Prop :=
  ∃ mid, ContainerRows m.requirements.val (alloc.vec.Vec.new _) mid ∧
    match m.address with
    | none => w = mid
    | some a => IncludeBinding mid a.binding w

theorem include_binding (v : Vec Str) (b : descriptor.Binding)
    (room : v.val.length+1 < UScalarTy.Usize.size) :
    Gives Eq (if b.per_item then do
        let name ← descriptor.Binding.container b
        let (_,w) ← descriptor.push_unique_text v name
        Result.ok w
      else Result.ok v) (IncludeBinding v b) := by
  by_cases per : b.per_item = true
  · rw [ite_eq_left per]
    conv => arg 3;ext;rw [IncludeBinding,ite_eq_left per]
    refine bind_fact (binding_container b) (fun name _ => ?_)
    obtain ⟨_,_,run,only⟩ := insert_exact v name room
    conv => arg 3;ext;simp only [only,core.result.Result.Ok.injEq]
    exact known run (ret rfl)
  rw [ite_eq_right per]
  conv => arg 3;ext;rw [IncludeBinding,ite_eq_right per]
  exact ret rfl

theorem include_length {v b w} (h : IncludeBinding v b w) : w.val.length ≤ v.val.length+1 := by
  unfold IncludeBinding at h
  split at h
  · obtain ⟨_,_,h⟩ := h;exact insert_size h
  cases h;omega

private theorem row_containers (xs : List descriptor.Requirement) (v : Vec Str)
    (cap : v.val.length + xs.length + 1 < UScalarTy.Usize.size) :
    ∃ mid, descriptor.register.item_containers_loop ⟨xs⟩ v = .ok mid ∧
      mid.val.length+1 < UScalarTy.Usize.size ∧ ∀ w, ContainerRows xs v w ↔ w = mid := by
  induction xs generalizing v with
  | nil =>
    refine ⟨v,rfl,cap,fun w => ⟨?_,fun h => h ▸ .nil rfl⟩⟩
    intro h; cases h with | nil eq => cases eq; rfl
  | cons r xs ih =>
    rw [List.length_cons] at cap
    obtain ⟨w,_,call,rfl,only⟩ := include_binding v r.binding (by omega)
    have step := (only _).mpr rfl
    have size := include_length step
    obtain ⟨mid,run,room,uniq⟩ := ih w (by omega)
    refine ⟨mid,?_,room,fun z => ⟨?_,fun eq => .on ⟨_,step,rfl⟩ ((uniq _).mpr eq)⟩⟩
    · let body := fun p : core.slice.iter.Iter descriptor.Requirement × Vec Str =>
        descriptor.register.item_containers_loop.body p.1 p.2
      have go : body (⟨r::xs⟩,v) = .ok (.cont (⟨xs⟩,w)) := by
        unfold body descriptor.register.item_containers_loop.body
        obtain ⟨id,eq⟩ := (binding_container r.binding).total
        obtain ⟨_,_,push,_⟩ := insert_exact v id (by omega)
        cases per : r.binding.per_item <;> simp [per,eq,push] at call ⊢ <;> exact call
      exact (iterate_step go).trans run
    intro h
    cases h with
    | on first tail =>
      obtain ⟨_,one,eq⟩ := first;cases eq;cases (only _).mp one;exact (uniq _).mp tail

theorem containers_give (m : descriptor.Method)
    (cap : m.requirements.val.length + 1 < UScalarTy.Usize.size) :
    Gives Eq (descriptor.register.item_containers m) (Containers m) := by
  obtain ⟨mid,run,room,only⟩ := row_containers m.requirements.val (alloc.vec.Vec.new _) (by simpa using cap)
  conv => arg 3;ext;simp only [Containers,only,exists_eq_left]
  unfold descriptor.register.item_containers
  refine known rfl (known run ?_)
  cases m.address with
  | none => exact ret rfl
  | some a => exact include_binding mid a.binding room

#print axioms container_gives
#print axioms containers_give
end AuthzProof.SchemaRules
