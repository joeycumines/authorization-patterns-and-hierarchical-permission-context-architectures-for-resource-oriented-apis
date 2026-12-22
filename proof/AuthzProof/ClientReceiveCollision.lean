module
public import AuthzProof.ClientStateScan
public import AuthzProof.ClientLaws

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Client
open Grants

def SharesRequested (a b : List name.Name) : Prop :=
  ∃ (x : name.Name), x ∈ a ∧ ∃ y ∈ b, x.path = y.path

def CollidingContexts (a b : context.Context) : Prop :=
  a.anchor.path = b.anchor.path ∨ SharesRequested b.requested_anchors.val a.requested_anchors.val

def ContextCollision (xs : List context.Context) : Prop :=
  ∃ i j : Nat, i < j ∧ ∃ a b, xs[i]? = some a ∧ xs[j]? = some b ∧ CollidingContexts a b

private theorem in_prior (a b : Slice name.Name) (i : Std.Usize) (lt : i.val < b.val.length) :
    Tests (client.requested_in_prior a b i) (∃ x ∈ a.val, x.path = b.val[i.val].path) := by
  let P (j : Nat) := ∃ x, a.val[j]? = some x ∧ x.path = b.val[i.val].path
  have law : Tests (client.requested_in_prior a b i) (∃ j, j < a.len.val ∧ P j) := by
    refine any_zero (client.requested_in_prior_loop.body a b i) a.len P ?_ ?_
    · intro j done
      simp [client.requested_in_prior_loop.body, show ¬ j < a.len from Nat.not_lt_of_ge done]
    · intro j earlier
      have inside : j.val < a.val.length := by simpa only [Slice.len_val] using earlier
      have read := List.getElem?_eq_getElem inside
      have inc := UScalar.add_of_lt j (⟨1,by decide⟩ : Std.Usize) (Nat.lt_of_le_of_lt earlier a.len.bound)
      by_cases eq : a.val[j.val].path = b.val[i.val].path <;>
        simp [P,read,client.requested_in_prior_loop.body,show j < a.len from earlier,
          Slice.index_usize_of_lt a j inside,Slice.index_usize_of_lt b i lt,nameEquality,eq,inc]
  apply law.same
  constructor
  · rintro ⟨j,_,x,read,eq⟩
    exact ⟨x,List.mem_of_getElem? read,eq⟩
  · rintro ⟨x,mem,eq⟩
    obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨within,_⟩ := List.getElem?_eq_some_iff.mp read
    exact ⟨j,by simpa only [Slice.len_val] using within,x,read,eq⟩

private theorem requested_collide (a b : Slice name.Name) :
    Tests (client.requested_lists_collide a b ZeroIndex) (SharesRequested a.val b.val) := by
  let P (i : Nat) := ∃ y, b.val[i]? = some y ∧ ∃ x ∈ a.val, x.path = y.path
  have law : Tests (client.requested_lists_collide a b ZeroIndex) (∃ i, i < b.len.val ∧ P i) := by
    refine any_zero (client.requested_lists_collide_loop.body a b) b.len P ?_ ?_
    · intro i endAt
      simp [client.requested_lists_collide_loop.body, show ¬ i < b.len from Nat.not_lt_of_ge endAt]
    · intro i earlier
      have inside : i.val < b.val.length := by simpa only [Slice.len_val] using earlier
      obtain ⟨v,check,exactly⟩ := in_prior a b i inside
      have inc := UScalar.add_of_lt i (⟨1,by decide⟩ : Std.Usize) (Nat.lt_of_le_of_lt earlier b.len.bound)
      cases v <;> simp [client.requested_lists_collide_loop.body,show i < b.len from earlier,check,inc,
        P,List.getElem?_eq_getElem inside,← exactly]
  apply law.same
  constructor
  · rintro ⟨i,_,y,read,x,mem,eq⟩
    exact ⟨x,mem,y,List.mem_of_getElem? read,eq⟩
  · rintro ⟨x,xmem,y,ymem,eq⟩
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp ymem
    obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp read
    exact ⟨i,by simpa only [Slice.len_val] using inside,y,read,x,xmem,eq⟩

private theorem anchor_claimed (xs : Slice context.Context) (j : Std.Usize) (inside : j.val < xs.val.length) :
    Tests (client.anchor_claimed xs j)
      (∃ i, i < j.val ∧ ∃ a, xs.val[i]? = some a ∧ a.anchor.path = xs.val[j.val].anchor.path) := by
  refine any_zero (client.anchor_claimed_loop.body xs j) j _ ?_ ?_
  · intro i endAt
    simp [client.anchor_claimed_loop.body,show ¬ i < j from Nat.not_lt_of_ge endAt]
  · intro i earlier
    have lt := Nat.lt_trans earlier inside
    have inc := UScalar.add_of_lt i (⟨1,by decide⟩ : Std.Usize) (Nat.lt_of_le_of_lt earlier j.bound)
    by_cases eq : xs.val[i.val].anchor.path = xs.val[j.val].anchor.path <;>
      simp [client.anchor_claimed_loop.body,show i < j from earlier,Slice.index_usize_of_lt xs i lt,
        Slice.index_usize_of_lt xs j inside,List.getElem?_eq_getElem lt,nameEquality,eq,inc]

private theorem requested_claimed (xs : Slice context.Context) (j : Std.Usize) (inside : j.val < xs.val.length) :
    Tests (client.requested_claimed xs j)
      (∃ i, i < j.val ∧ ∃ a, xs.val[i]? = some a ∧
        SharesRequested xs.val[j.val].requested_anchors.val a.requested_anchors.val) := by
  simp only [client.requested_claimed,Slice.index_usize_of_lt xs j inside,bind_ok]
  refine any_zero (client.requested_claimed_loop.body xs j xs.val[j.val]) j _ ?_ ?_
  · intro i endAt
    simp [client.requested_claimed_loop.body,show ¬ i < j from Nat.not_lt_of_ge endAt]
  · intro i earlier
    have lt := Nat.lt_trans earlier inside
    obtain ⟨v,check,exactly⟩ := requested_collide xs.val[j.val].requested_anchors xs.val[i.val].requested_anchors
    have inc := UScalar.add_of_lt i (⟨1,by decide⟩ : Std.Usize) (Nat.lt_of_le_of_lt earlier j.bound)
    cases v <;>
      simp [client.requested_claimed_loop.body,show i < j from earlier,Slice.index_usize_of_lt xs i lt,
        alloc.vec.Vec.deref_eq, check,List.getElem?_eq_getElem lt,← exactly,inc]

theorem response_context_collision (xs : Slice context.Context) :
    Tests (client.response_context_collision xs) (ContextCollision xs.val) := by
  let P (j : Nat) := ∃ i, i < j ∧ ∃ a b, xs.val[i]? = some a ∧ xs.val[j]? = some b ∧ CollidingContexts a b
  have law : Tests (client.response_context_collision xs) (∃ j, j < xs.len.val ∧ P j) := by
    refine any_zero (client.response_context_collision_loop.body xs) xs.len P ?_ ?_
    · intro j endAt
      simp [client.response_context_collision_loop.body,show ¬ j < xs.len from Nat.not_lt_of_ge endAt]
    · intro j lt
      have inside : j.val < xs.val.length := by simpa only [Slice.len_val] using lt
      obtain ⟨b,anchor,anchorSpec⟩ := anchor_claimed xs j inside
      obtain ⟨q,requested,requestedSpec⟩ := requested_claimed xs j inside
      have shape : P j.val ↔ b = true ∨ q = true := by
        have here : xs.val[j.val]? = some xs.val[j.val] := List.getElem?_eq_getElem inside
        constructor
        · rintro ⟨i,earlier,a,k,read,atK,matchAnchor | shares⟩
          · cases Option.some.inj (atK.symm.trans here)
            exact .inl (anchorSpec.mpr ⟨i,earlier,a,read,matchAnchor⟩)
          · cases Option.some.inj (atK.symm.trans here)
            exact .inr (requestedSpec.mpr ⟨i,earlier,a,read,shares⟩)
        · rintro (anchorHit | requestHit)
          · obtain ⟨i,earlier,a,read,eq⟩ := anchorSpec.mp anchorHit
            exact ⟨i,earlier,a,_,read,here,.inl eq⟩
          · obtain ⟨i,earlier,a,read,eq⟩ := requestedSpec.mp requestHit
            exact ⟨i,earlier,a,_,read,here,.inr eq⟩
      have inc := UScalar.add_of_lt j (⟨1,by decide⟩ : Std.Usize) (Nat.lt_of_le_of_lt lt xs.len.bound)
      cases b <;> cases q <;>
        simp [client.response_context_collision_loop.body,show j < xs.len from lt,anchor,requested,inc,shape]
  apply law.same
  constructor
  · rintro ⟨j,_,i,lt,a,b,left,right,collided⟩
    exact ⟨i,j,lt,a,b,left,right,collided⟩
  · rintro ⟨i,j,lt,a,b,left,right,collided⟩
    obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp right
    exact ⟨j,by simpa only [Slice.len_val] using inside,i,lt,a,b,left,right,collided⟩

#print axioms response_context_collision
end AuthzProof.Client
