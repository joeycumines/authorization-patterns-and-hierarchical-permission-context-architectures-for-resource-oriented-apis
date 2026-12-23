module
public import AuthzProof.PatternReads
public import AuthzProof.ContextCodecAnchors

/-! Reading a message one part at a time. Each stage names the first part that
    can refuse, so a law built from stages fixes the error returned as well as
    the value. A repeated part reads in order and refuses at the first element
    that would refuse on its own. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.ContextWire
open Triple

/-- A program and the law of its answer. -/
def Runs1 {α : Type} (p : Result α) (law : α → Prop) : Prop := ∃ r, p = .ok r ∧ law r

/-- A law with room for one answer. -/
def Sole {α : Type} (law : α → Prop) : Prop := ∀ a b, law a → law b → a = b

theorem exact_of {α : Type} {p : Result α} {law : α → Prop} (h : Runs1 p law) (sole : Sole law) (r : α) :
    p = .ok r ↔ law r := by
  obtain ⟨found, eq, holds⟩ := h
  rw [eq, Result.ok.injEq]
  exact ⟨fun h => h ▸ holds, sole _ _ holds⟩

/-- A field may refuse; the next stage reads only a successful field. -/
inductive Then (read : Answer α → Prop) (next : α → Answer β → Prop) : Answer β → Prop
  | ok (found : read (.Ok a)) (further : next a r) : Then read next r
  | err (failed : read (.Err err)) : Then read next (.Err err)

theorem Then.unique {read : Answer α → Prop} {next : α → Answer β → Prop}
    (rUnique : ∀ {a b}, read a → read b → a = b)
    (nUnique : ∀ x {a b}, next x a → next x b → a = b) {a b}
    (left : Then read next a) (right : Then read next b) : a = b := by
  cases left with
  | ok found further =>
    cases right with
    | ok found' further' => cases rUnique found found'; exact nUnique _ further further'
    | err failed => cases rUnique found failed
  | err failed =>
    cases right with
    | ok found _ => cases rUnique failed found
    | err failed' => exact congrArg core.result.Result.Err (core.result.Result.Err.inj (rUnique failed failed'))

theorem Sole.stage {α β : Type} {read : Answer α → Prop} {next : α → Answer β → Prop}
    (first : Sole read) (rest : ∀ a, Sole (next a)) : Sole (Then read next) := fun _ _ h g =>
  Then.unique (first _ _) (fun a => rest a _ _) h g

theorem stage_ok {α β : Type} {p : Result (Answer β)} {read : Answer α → Prop} {next : α → Answer β → Prop} {a : α}
    (found : read (.Ok a)) (h : Runs1 p (next a)) : Runs1 p (Then read next) :=
  h.imp fun _ ⟨e, l⟩ => ⟨e, .ok found l⟩

theorem stage_err {α β : Type} {p : Result (Answer β)} {read : Answer α → Prop} {next : α → Answer β → Prop} {e}
    (failed : read (.Err e)) (h : p = .ok (.Err e)) : Runs1 p (Then read next) := ⟨_, h, .err failed⟩

/-- A loop each of whose turns goes on with a smaller rank or ends well. -/
theorem turns_total {σ β : Type} [LoopBound σ] {body : σ → Result (ControlFlow σ β)}
    (I : σ → Prop) (rank : σ → Nat) (Q : β → Prop)
    (step : ∀ s, I s → (∃ t, body s = .ok (.cont t) ∧ I t ∧ rank t < rank s) ∨ (∃ r, body s = .ok (.done r) ∧ Q r))
    (s : σ) (start : I s) (fits : rank s < LoopBound.steps s) : Runs1 (loop body s) Q := by
  refine total (loop_total I rank Q (fun s inv => total_iff.mpr fun _ => ?_) s start fits) trivial
  rcases step s inv with ⟨t, run, next⟩ | ⟨r, run, last⟩
  · exact ⟨_, run, next⟩
  · exact ⟨_, run, last⟩

/-! ## Repeated parts -/

inductive ListReads (read : α → Answer β → Prop) : List α → Answer (List β) → Prop
  | empty : ListReads read [] (.Ok [])
  | readOne (head : read a (.Ok b)) (tail : ListReads read as (.Ok bs)) :
      ListReads read (a :: as) (.Ok (b :: bs))
  | stop (head : read a (.Err err)) : ListReads read (a :: as) (.Err err)
  | badTail (head : read a (.Ok b)) (tail : ListReads read as (.Err err)) :
      ListReads read (a :: as) (.Err err)

theorem ListReads.unique {read : α → Answer β → Prop}
    (single : ∀ x {a b}, read x a → read x b → a = b)
    {items a b} (h : ListReads read items a) (g : ListReads read items b) : a = b := by
  induction h generalizing b with
  | empty => cases g; rfl
  | readOne head _ ih =>
    cases g with
    | readOne second tail => cases single _ head second; cases ih tail; rfl
    | stop bad => cases single _ head bad
    | badTail _ bad => cases ih bad
  | stop head =>
    cases g with
    | stop bad => exact congrArg core.result.Result.Err (core.result.Result.Err.inj (single _ head bad))
    | readOne first _ | badTail first _ => cases single _ head first
  | badTail head _ ih =>
    cases g with
    | stop bad => cases single _ head bad
    | readOne _ tail => cases ih tail
    | badTail _ bad => exact ih bad

theorem ListReads.count {α β : Type} {read : α → Answer β → Prop} {xs : List α} {ys : List β}
    (h : ListReads read xs (.Ok ys)) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih => cases h with | readOne _ t => simp [ih t]

theorem ListReads.snoc {α β : Type} {read : α → Answer β → Prop} {xs : List α} {ys : List β} {x : α} {y : β}
    (before : ListReads read xs (.Ok ys)) (last : read x (.Ok y)) :
    ListReads read (xs ++ [x]) (.Ok (ys ++ [y])) := by
  induction xs generalizing ys with
  | nil => cases before; exact .readOne last .empty
  | cons a as ih => cases before with | readOne h t => exact .readOne h (ih t)

theorem ListReads.fails {α β : Type} {read : α → Answer β → Prop} {xs rest : List α} {ys : List β} {x : α} {e}
    (before : ListReads read xs (.Ok ys)) (last : read x (.Err e)) :
    ListReads read (xs ++ x :: rest) (.Err e) := by
  induction xs generalizing ys with
  | nil => exact .stop last
  | cons a as ih => cases before with | readOne h t => exact .badTail h (ih t)

/-- Every occurrence in order, or the refusal of the first that has one. -/
def Each {α β : Type} (read : α → Answer β → Prop) (items : List α) : Answer (Vec β) → Prop
  | .Ok all => ListReads read items (.Ok all.val)
  | .Err e => ListReads read items (.Err e)

theorem sole_each {α β : Type} {read : α → Answer β → Prop} (single : ∀ x, Sole (read x)) (items : List α) :
    Sole (Each read items) := by
  intro a b h g
  cases a <;> cases b
  · exact congrArg core.result.Result.Ok (Slice.val_inj (core.result.Result.Ok.inj
      (ListReads.unique (fun x => single x _ _) h g)))
  · cases ListReads.unique (fun x => single x _ _) h g
  · cases ListReads.unique (fun x => single x _ _) h g
  · exact congrArg core.result.Result.Err (core.result.Result.Err.inj
      (ListReads.unique (fun x => single x _ _) h g))

/-- The loop every repeated field is read with. -/
theorem each_total {β γ : Type} (raw : ByteVectors) {read : Vec Std.U8 → Answer β → Prop}
    (single : Vec Std.U8 → Result (Answer β)) (reads : ∀ v, Runs1 (single v) (read v))
    {body : Vec β × Std.Usize → Result (ControlFlow (Vec β × Std.Usize) (Answer γ))} (finish : Vec β → γ)
    (stop : ∀ acc i, raw.val.length ≤ i.val → body (acc, i) = .ok (.done (.Ok (finish acc))))
    (turn : ∀ acc i v, raw.val[i.val]? = some v → body (acc, i) = (do
      let r ← single v
      match r with
      | .Ok b => do
        let next ← alloc.vec.Vec.push acc b
        let j ← i + (⟨1, by decide⟩ : Std.Usize)
        .ok (.cont (next, j))
      | .Err e => .ok (.done (.Err e)))) :
    Runs1 (loop body (Vec.new β, (⟨0, by decide⟩ : Std.Usize)))
      (Then (Each read raw.val) fun all r => r = .Ok (finish all)) := by
  have bound := raw.bound
  refine total (loop_total (body := body)
    (fun s => ∃ pre rest, raw.val = pre ++ rest ∧ s.2.val = pre.length ∧ s.1.val.length = pre.length ∧
      ListReads read pre (.Ok s.1.val))
    (fun s => raw.val.length - s.2.val) _ ?_ (Vec.new β, (⟨0, by decide⟩ : Std.Usize))
    ⟨[], raw.val, rfl, rfl, rfl, .empty⟩ (by change raw.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro ⟨acc, i⟩ ⟨pre, rest, split, at_, count, inv⟩
  dsimp only at at_ count inv
  refine total_iff.mpr fun _ => ?_
  cases rest with
  | nil =>
    refine ⟨_, stop acc i (by rw [split, at_]; simp), ?_⟩
    exact .ok (show Each read raw.val (.Ok acc) by rw [split, List.append_nil]; exact inv) rfl
  | cons v rest =>
    have here : raw.val[i.val]? = some v := by rw [split, at_]; simp
    have long : raw.val.length = pre.length + (rest.length + 1) := by rw [split]; simp
    obtain ⟨r, run, law⟩ := reads v
    rw [turn acc i v here, run, bind_ok]
    cases r with
    | Err e => exact ⟨_, rfl, .err (show ListReads read raw.val (.Err e) by rw [split]; exact inv.fails law)⟩
    | Ok b =>
      dsimp only
      rw [alloc.vec.Vec.push_of_lt acc b (by omega), bind_ok,
        show i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ from UScalar.add_eq_ok_iff.mpr rfl, bind_ok]
      refine ⟨_, rfl, ⟨pre ++ [v], rest, by simp [split], by simp [at_], by simp [count], inv.snoc law⟩, ?_⟩
      change raw.val.length - (i.val + 1) < raw.val.length - i.val
      omega

theorem list_total {β : Type} (raw : ByteVectors) {read : Vec Std.U8 → Answer β → Prop}
    {single : Vec Std.U8 → Result (Answer β)} (reads : ∀ v, Runs1 (single v) (read v))
    {body : Vec β × Std.Usize → Result (ControlFlow (Vec β × Std.Usize) (Answer (Vec β)))}
    (stop : ∀ acc i, raw.val.length ≤ i.val → body (acc, i) = .ok (.done (.Ok acc)))
    (turn : ∀ acc i v, raw.val[i.val]? = some v → body (acc, i) = (do
      let r ← single v
      match r with
      | .Ok b => do
        let next ← alloc.vec.Vec.push acc b
        let j ← i + (⟨1, by decide⟩ : Std.Usize)
        .ok (.cont (next, j))
      | .Err e => .ok (.done (.Err e)))) :
    Runs1 (loop body (Vec.new β, (⟨0, by decide⟩ : Std.Usize))) (Each read raw.val) := by
  obtain ⟨r, run, law⟩ := each_total raw single reads (fun all => all) stop turn
  refine ⟨r, run, ?_⟩
  cases law with
  | ok found same => cases same; exact found
  | err failed => exact failed

end AuthzProof.ContextWire
