module
public import AuthzProof.ReadQueue

/-! Indexed handler scans. A short circuit preserves the state accumulated
    up to the refusal. That state still matters when an enclosing partial
    batch continues to the next item. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Enforcement
open Gives SchemaRules

abbrev Update (σ : Type) := core.result.Result Unit server.Status × σ
abbrev Turn (σ : Type) := ControlFlow (σ × Std.Usize) (Update σ)

inductive Updated (j : Std.Usize) : Turn σ → Update σ → Prop
  | more {s} : Updated j (.cont (s,j)) (.Ok (),s)
  | stop {s e} : Updated j (.done (.Err e,s)) (.Err e,s)

inductive Walk (turn : Std.Usize → α → σ → Update σ → Prop) :
    Nat → List α → σ → Update σ → Prop
  | nil {i s} : Walk turn i [] s (.Ok (),s)
  | more {i : Std.Usize} {n x xs s t out} : i.val = n → turn i x s (.Ok (),t) →
      Walk turn (n+1) xs t out → Walk turn n (x::xs) s out
  | stop {i : Std.Usize} {n x xs s t e} : i.val = n → turn i x s (.Err e,t) →
      Walk turn n (x::xs) s (.Err e,t)

theorem walk {α σ : Type} (data : Slice α) (body : σ × Std.Usize → Result (Turn σ))
    (turn : Std.Usize → α → σ → Update σ → Prop)
    (inv : Nat → σ → Prop)
    (stop : ∀ s i, i.val = data.val.length → inv i.val s → body (s,i) = .ok (.done (.Ok (),s)))
    (next : ∀ s (i j : Std.Usize) x, data.val[i.val]? = some x → j.val = i.val+1 → inv i.val s →
      Gives (Updated j) (body (s,i)) (turn i x s) ∧
        ∀ t, turn i x s (.Ok (),t) → inv j.val t)
    (s : σ) (start : inv 0 s) :
    Gives Eq (loop body (s,(⟨0,by decide⟩ : Std.Usize))) (Walk turn 0 data.val s) := by
  suffices rest : ∀ (xs : List α) (s : σ) (i : Std.Usize) (fuel : Nat),
      i.val + xs.length = data.val.length → data.val.drop i.val = xs →
      xs.length < fuel → inv i.val s → Gives Eq (iterate body fuel (s,i)) (Walk turn i.val xs s) by
    exact rest _ s ⟨0,by decide⟩ _ (Nat.zero_add _) rfl data.bound start
  intro xs
  induction xs with
  | nil =>
    intro s i fuel len _ budget h
    cases fuel with
    | zero => omega
    | succ fuel =>
      exact ⟨_,_,iterate_done (stop _ i (by simpa using len) h),rfl,
        fun _ => ⟨by intro w;cases w;rfl,by rintro rfl;exact .nil⟩⟩
  | cons x xs ih =>
    intro s i fuel len eq budget h
    rw [List.length_cons] at len budget
    have lt : i.val < data.val.length := by omega
    rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at eq
    have read : data.val[i.val]? = some x := by rw [List.getElem?_eq_getElem lt,eq.1]
    let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt data.bound⟩
    obtain ⟨⟨flow,result,run,view,only⟩,preserve⟩ := next s i j x read rfl h
    cases fuel with
    | zero => omega
    | succ fuel =>
      have step := (only _).mpr rfl
      cases view with
      | stop =>
        refine ⟨_,_,iterate_done run,rfl,fun r => ⟨?_,fun e => e.symm ▸ .stop rfl step⟩⟩
        intro w
        cases w with
        | more num head _ => rw [UScalar.val_inj num] at head;cases (only _).mp head
        | stop num head => rw [UScalar.val_inj num] at head;exact (only _).mp head
      | @more t =>
        obtain ⟨o,_,done,rfl,spec⟩ := ih t j fuel (by dsimp [j];omega) eq.2 (by omega) (preserve t step)
        refine ⟨o,o,(iterate_step run).trans done,rfl,fun r =>
          ⟨?_,fun e => .more rfl step ((spec _).mpr e)⟩⟩
        intro w
        cases w with
        | stop num head => rw [UScalar.val_inj num] at head;cases (only _).mp head
        | more num head tail =>
          rw [UScalar.val_inj num] at head
          cases (only _).mp head;exact (spec _).mp tail

theorem test_result {x P} (test : Grants.Tests x P) :
    Gives Eq x (fun b => b = true ↔ P) := by
  obtain ⟨b,run,iff⟩ := test
  exact ⟨_,_,run,rfl,fun v => by rw [← iff];cases b <;> cases v <;> simp⟩

theorem append_result {α : Type} (xs : Slice α) (x : α)
    (room : xs.val.length + 1 < UScalarTy.Usize.size) :
    Gives Eq (alloc.vec.Vec.push xs x) (fun v => v.val = xs.val ++ [x]) := by
  refine ⟨_,_,alloc.vec.Vec.push_of_lt xs x room,rfl,fun _ => ⟨fun h => Slice.val_inj h,?_⟩⟩
  rintro rfl; rfl

#print axioms walk
end AuthzProof.Enforcement
