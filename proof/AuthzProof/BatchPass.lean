module
public import AuthzProof.HandlerScan

/-! Each batch pass visits the original slots in order. A slot never
    shifts when another item is rejected. The three generated loops
    carry different tuples; `cursor` and `pack` only describe their
    layouts. Neither supplies a transition or computes a result. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Enforcement
open Gives SchemaRules

abbrev Items := Slice request.Item
abbrev ItemStep (σ β : Type) := Std.Usize → request.Item → σ → Sum σ β → Prop

inductive Pass (step : ItemStep σ β) (finish : σ → β → Prop) :
    Nat → List request.Item → σ → β → Prop
  | endAt : finish s r → Pass step finish n [] s r
  | stop {i : Std.Usize} : i.val = n → step i x s (.inr r) → Pass step finish n (x::xs) s r
  | more {i : Std.Usize} : i.val = n → step i x s (.inl t) →
      Pass step finish (n+1) xs t r → Pass step finish n (x::xs) s r

inductive PassView (cursor : σ → Std.Usize → κ) (pack : β → γ) (j : Std.Usize) :
    ControlFlow κ γ → Sum σ β → Prop
  | more : PassView cursor pack j (.cont (cursor t j)) (.inl t)
  | stop : PassView cursor pack j (.done (pack y)) (.inr y)

def EndsAt (pack : β → γ) (flow : ControlFlow κ γ) (value : β) := flow = .done (pack value)

def PassLaw (items : Items) (cursor : σ → Std.Usize → κ) (pack : β → γ)
    (body : κ → Result (ControlFlow κ γ)) (step : ItemStep σ β) (finish : σ → β → Prop)
    (inv : Nat → List request.Item → σ → Prop) (post : β → Prop) :=
  (∀ s (i : Std.Usize), i.val = items.val.length → inv i.val [] s →
    Gives (EndsAt pack) (body (cursor s i)) (finish s) ∧ ∀ r, finish s r → post r) ∧
  (∀ s (i j : Std.Usize) x xs, items.val[i.val]? = some x → j.val = i.val+1 →
    inv i.val (x::xs) s →
    Gives (PassView cursor pack j) (body (cursor s i)) (step i x s) ∧
    (∀ t, step i x s (.inl t) → inv j.val xs t) ∧ (∀ r, step i x s (.inr r) → post r))

theorem PassLaw.exact {items : Items} {cursor : σ → Std.Usize → κ} {pack : β → γ}
    {body step finish inv post}
    (law : PassLaw items cursor pack body step finish inv post)
    (s : σ) (start : inv 0 items.val s) {fuel} (room : items.val.length < fuel) :
    Gives (fun result value => result = pack value)
      (iterate body fuel (cursor s ⟨0,by decide⟩)) (Pass step finish 0 items.val s) ∧
    ∀ r, Pass step finish 0 items.val s r → post r := by
  suffices rest : ∀ (xs : List request.Item) (s : σ) (i : Std.Usize) (fuel : Nat),
      i.val + xs.length = items.val.length → items.val.drop i.val = xs →
      xs.length < fuel → inv i.val xs s →
      Gives (fun result value => result = pack value)
        (iterate body fuel (cursor s i)) (Pass step finish i.val xs s) ∧
        ∀ r, Pass step finish i.val xs s r → post r from
    rest _ s ⟨0,by decide⟩ fuel (Nat.zero_add _) rfl room start
  intro xs
  induction xs with
  | nil =>
    intro s i fuel len _ budget ok
    obtain ⟨⟨_,r,run,view,only⟩,safe⟩ := law.1 s i len ok
    unfold EndsAt at view
    rw [view] at run
    cases fuel with
    | zero => omega
    | succ fuel =>
      refine ⟨⟨_,_,iterate_done run,rfl,fun v => ⟨?_,fun e => .endAt ((only _).mpr e)⟩⟩,?_⟩
      · intro h;cases h with | endAt h => exact (only _).mp h
      intro v h;cases h with | endAt h => exact safe _ h
  | cons x xs ih =>
    intro s i fuel len eq budget ok
    rw [List.length_cons] at len budget
    have lt : i.val < items.val.length := by omega
    rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at eq
    have atX : items.val[i.val]? = some x := by rw [List.getElem?_eq_getElem lt,eq.1]
    let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt items.bound⟩
    obtain ⟨⟨flow,v,run,view,only⟩,more,stop⟩ := law.2 s i j x xs atX rfl ok
    have head := (only _).mpr rfl
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases view with
      | @stop y =>
        have one : ∀ r, Pass step finish i.val (x::xs) s r ↔ r = y := by
          intro r
          refine ⟨?_,fun e => e.symm ▸ .stop rfl head⟩
          intro h
          cases h with
          | more num turn _ => rw [UScalar.val_inj num] at turn;cases (only _).mp turn
          | stop num turn => rw [UScalar.val_inj num] at turn;exact Sum.inr.inj ((only _).mp turn)
        exact ⟨⟨_,_,iterate_done run,rfl,one⟩,fun r h => ((one _).mp h).symm ▸ stop _ head⟩
      | @more t =>
        obtain ⟨⟨_,r,done,rfl,spec⟩,safe⟩ := ih t j fuel
          (by dsimp [j];omega) eq.2 (by omega) (more _ head)
        have one : ∀ u, Pass step finish i.val (x::xs) s u ↔ u = r := by
          intro u
          refine ⟨?_,fun e => .more rfl head ((spec _).mpr e)⟩
          intro h
          cases h with
          | stop num turn => rw [UScalar.val_inj num] at turn;cases (only _).mp turn
          | more num turn tail =>
            rw [UScalar.val_inj num] at turn
            cases (only _).mp turn
            exact (spec _).mp tail
        exact ⟨⟨_,_,(iterate_step run).trans done,rfl,one⟩,
          fun u h => safe _ ((spec _).mpr ((one _).mp h))⟩

#print axioms PassLaw.exact
end AuthzProof.Enforcement
