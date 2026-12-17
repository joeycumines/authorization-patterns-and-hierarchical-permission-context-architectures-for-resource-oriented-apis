module
public import AuthzProof.ContextExtraLaws
public import AuthzProof.Json
public import AuthzProof.Binary
public import AuthzProof.ProtoJson

/-! Companion laws completing the permission-context projection and wire
    boundary.  This module builds only on existing generated definitions and
    previously compiled universal laws; it adds no implementations. -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
open alloc.vec (Vec)
namespace AuthzProof.ContextProjectComplete
open AuthzProof
open AuthzProof.ContextExtraLaws

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

-- ------------------------------------------------------------------
-- Exact accumulation of projected contexts (`project_loop`)

/-- Relational specification of projecting a remaining resolved-anchor list.
    Each successful step calls `project_context` on the next anchor and pushes
    the resulting context onto the accumulator; failures and exhaustion
    propagate unchanged. -/
inductive ProjectRel (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (profile : context.Profile) (budget : Option Std.Usize) :
    List (name.Name × Vec name.Name) → Vec context.Context →
    Vec context.KeySet → Result (Vec context.Context × Vec context.KeySet) → Prop
  | nil (acc : Vec context.Context) (ks : Vec context.KeySet) :
      ProjectRel catalog rules profile budget [] acc ks (.ok (acc, ks))
  | cons_ok {anchor : name.Name} {requested : Vec name.Name}
      {rest : List (name.Name × Vec name.Name)}
      {acc : Vec context.Context} {ks : Vec context.KeySet}
      {ctx : context.Context} {ks1 : Vec context.KeySet}
      {acc1 : Vec context.Context}
      {res : Result (Vec context.Context × Vec context.KeySet)}
      (hstep : context.project_context catalog rules anchor requested
        profile budget ks = .ok (ctx, ks1))
      (hpush : alloc.vec.Vec.push acc ctx = .ok acc1)
      (hrec : ProjectRel catalog rules profile budget rest acc1 ks1 res) :
      ProjectRel catalog rules profile budget
        ((anchor, requested) :: rest) acc ks res
  | cons_fail {anchor : name.Name} {requested : Vec name.Name}
      {rest : List (name.Name × Vec name.Name)}
      {acc : Vec context.Context} {ks : Vec context.KeySet} {e : Error}
      (hstep : context.project_context catalog rules anchor requested
        profile budget ks = .fail e) :
      ProjectRel catalog rules profile budget
        ((anchor, requested) :: rest) acc ks (.fail e)
  | cons_exhausted {anchor : name.Name} {requested : Vec name.Name}
      {rest : List (name.Name × Vec name.Name)}
      {acc : Vec context.Context} {ks : Vec context.KeySet}
      (hstep : context.project_context catalog rules anchor requested
        profile budget ks = .exhausted) :
      ProjectRel catalog rules profile budget
        ((anchor, requested) :: rest) acc ks .exhausted

private theorem project_loop_body_nil
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (profile : context.Profile) (budget : Option Std.Usize)
    (acc : Vec context.Context) (ks : Vec context.KeySet) :
    context.project_loop.body catalog rules profile budget
        (⟨[]⟩ : core.slice.iter.Iter (name.Name × Vec name.Name)) acc ks =
      .ok (.done (acc, ks)) := by
  simp [context.project_loop.body, IteratorSliceIter.next_nil]

private theorem project_loop_step_ok
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (profile : context.Profile) (budget : Option Std.Usize)
    (anchor : name.Name) (requested : Vec name.Name)
    (tail : List (name.Name × Vec name.Name))
    (acc acc1 : Vec context.Context) (ks ks1 : Vec context.KeySet)
    (ctx : context.Context)
    (hstep : context.project_context catalog rules anchor requested
      profile budget ks = .ok (ctx, ks1))
    (hpush : alloc.vec.Vec.push acc ctx = .ok acc1) :
    context.project_loop
        (⟨(anchor, requested) :: tail⟩ :
          core.slice.iter.Iter (name.Name × Vec name.Name))
        catalog rules profile budget acc ks =
      context.project_loop ⟨tail⟩ catalog rules profile budget acc1 ks1 := by
  have hbody : context.project_loop.body catalog rules profile budget
      ⟨(anchor, requested) :: tail⟩ acc ks =
      .ok (.cont (⟨tail⟩, acc1, ks1)) := by
    simp [context.project_loop.body, IteratorSliceIter.next_cons, hstep, hpush,
      bind_ok, alloc.vec.Vec.deref_eq]
  unfold context.project_loop loop
  change iterate (fun state : core.slice.iter.Iter (name.Name × Vec name.Name) ×
      Vec context.Context × Vec context.KeySet =>
      context.project_loop.body catalog rules profile budget
        state.1 state.2.1 state.2.2)
    (tail.length + 1 + 1) (⟨(anchor, requested) :: tail⟩, acc, ks) =
    iterate (fun state : core.slice.iter.Iter (name.Name × Vec name.Name) ×
      Vec context.Context × Vec context.KeySet =>
      context.project_loop.body catalog rules profile budget
        state.1 state.2.1 state.2.2)
    (tail.length + 1) (⟨tail⟩, acc1, ks1)
  rw [iterate]
  simp [hbody]

private theorem project_loop_step_fail
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (profile : context.Profile) (budget : Option Std.Usize)
    (anchor : name.Name) (requested : Vec name.Name)
    (tail : List (name.Name × Vec name.Name))
    (acc : Vec context.Context) (ks : Vec context.KeySet) (e : Error)
    (hstep : context.project_context catalog rules anchor requested
      profile budget ks = .fail e) :
    context.project_loop
        (⟨(anchor, requested) :: tail⟩ :
          core.slice.iter.Iter (name.Name × Vec name.Name))
        catalog rules profile budget acc ks = .fail e := by
  have hbody : context.project_loop.body catalog rules profile budget
      ⟨(anchor, requested) :: tail⟩ acc ks = .fail e := by
    simp [context.project_loop.body, IteratorSliceIter.next_cons, hstep,
      bind_fail, bind_ok, alloc.vec.Vec.deref_eq]
  unfold context.project_loop loop
  change iterate (fun state : core.slice.iter.Iter (name.Name × Vec name.Name) ×
      Vec context.Context × Vec context.KeySet =>
      context.project_loop.body catalog rules profile budget
        state.1 state.2.1 state.2.2)
    (tail.length + 1 + 1) (⟨(anchor, requested) :: tail⟩, acc, ks) = .fail e
  rw [iterate]
  simp [hbody]

private theorem project_loop_step_exhausted
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (profile : context.Profile) (budget : Option Std.Usize)
    (anchor : name.Name) (requested : Vec name.Name)
    (tail : List (name.Name × Vec name.Name))
    (acc : Vec context.Context) (ks : Vec context.KeySet)
    (hstep : context.project_context catalog rules anchor requested
      profile budget ks = .exhausted) :
    context.project_loop
        (⟨(anchor, requested) :: tail⟩ :
          core.slice.iter.Iter (name.Name × Vec name.Name))
        catalog rules profile budget acc ks = .exhausted := by
  have hbody : context.project_loop.body catalog rules profile budget
      ⟨(anchor, requested) :: tail⟩ acc ks = .exhausted := by
    simp [context.project_loop.body, IteratorSliceIter.next_cons, hstep,
      bind_exhausted, bind_ok, alloc.vec.Vec.deref_eq]
  unfold context.project_loop loop
  change iterate (fun state : core.slice.iter.Iter (name.Name × Vec name.Name) ×
      Vec context.Context × Vec context.KeySet =>
      context.project_loop.body catalog rules profile budget
        state.1 state.2.1 state.2.2)
    (tail.length + 1 + 1) (⟨(anchor, requested) :: tail⟩, acc, ks) = .exhausted
  rw [iterate]
  simp [hbody]

private theorem project_loop_nil
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (profile : context.Profile) (budget : Option Std.Usize)
    (acc : Vec context.Context) (ks : Vec context.KeySet) :
    context.project_loop (⟨[]⟩ : core.slice.iter.Iter (name.Name × Vec name.Name))
        catalog rules profile budget acc ks = .ok (acc, ks) := by
  have hbody := project_loop_body_nil catalog rules profile budget acc ks
  unfold context.project_loop loop
  change iterate (fun state : core.slice.iter.Iter (name.Name × Vec name.Name) ×
      Vec context.Context × Vec context.KeySet =>
      context.project_loop.body catalog rules profile budget
        state.1 state.2.1 state.2.2) 1
    (⟨[]⟩, acc, ks) = .ok (acc, ks)
  rw [iterate]
  simp [hbody]

/-- Every witness of the relational projection specification is resolved by
    `project_loop` itself, with no hidden totality assumption. -/
theorem project_loop_eq_of_rel
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (profile : context.Profile) (budget : Option Std.Usize) :
    ∀ (rest : List (name.Name × Vec name.Name))
      (acc : Vec context.Context) (ks : Vec context.KeySet)
      (out : Result (Vec context.Context × Vec context.KeySet)),
      ProjectRel catalog rules profile budget rest acc ks out →
      context.project_loop ⟨rest⟩ catalog rules profile budget acc ks = out := by
  intro rest
  induction rest with
  | nil =>
    intro acc ks out hrel
    cases hrel
    exact project_loop_nil catalog rules profile budget acc ks
  | cons p tail ih =>
    rcases p with ⟨anchor, requested⟩
    intro acc ks out hrel
    cases hrel with
    | cons_ok hstep hpush hrec =>
      rw [project_loop_step_ok catalog rules profile budget anchor requested
        tail acc _ ks _ _ hstep hpush]
      exact ih _ _ out hrec
    | cons_fail hstep =>
      exact project_loop_step_fail catalog rules profile budget anchor requested
        tail acc ks _ hstep
    | cons_exhausted hstep =>
      exact project_loop_step_exhausted catalog rules profile budget anchor requested
        tail acc ks hstep

/-- Under an explicit capacity bound, `project_loop` has a value described by
    `ProjectRel` (possibly propagating an inner failure or exhaustion). -/
theorem project_loop_total
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (profile : context.Profile) (budget : Option Std.Usize) :
    ∀ (rest : List (name.Name × Vec name.Name))
      (acc : Vec context.Context) (ks : Vec context.KeySet),
      acc.val.length + rest.length < UScalarTy.Usize.size →
      ∃ out, ProjectRel catalog rules profile budget rest acc ks out ∧
        context.project_loop ⟨rest⟩ catalog rules profile budget acc ks = out := by
  intro rest
  induction rest with
  | nil =>
    intro acc ks _
    exact ⟨.ok (acc, ks), ProjectRel.nil acc ks,
      project_loop_nil catalog rules profile budget acc ks⟩
  | cons p tail ih =>
    rcases p with ⟨anchor, requested⟩
    intro acc ks hroom
    simp only [List.length_cons] at hroom
    cases hstep : context.project_context catalog rules anchor requested
        profile budget ks with
    | ok pair =>
      rcases pair with ⟨ctx, ks1⟩
      have hroomPush : acc.val.length + 1 < UScalarTy.Usize.size := by omega
      let acc1 : Vec context.Context :=
        ⟨acc.val ++ [ctx], by simpa using hroomPush⟩
      have hpush : alloc.vec.Vec.push acc ctx = .ok acc1 :=
        alloc.vec.Vec.push_of_lt acc ctx hroomPush
      have hroom1 : acc1.val.length + tail.length < UScalarTy.Usize.size := by
        change (acc.val ++ [ctx]).length + tail.length < UScalarTy.Usize.size
        simp only [List.length_append, List.length_singleton]
        omega
      obtain ⟨out, hrel, hloop⟩ := ih acc1 ks1 hroom1
      refine ⟨out, ?_, ?_⟩
      · exact ProjectRel.cons_ok hstep hpush hrel
      · rw [project_loop_step_ok catalog rules profile budget anchor requested
          tail acc acc1 ks ks1 ctx hstep hpush]
        exact hloop
    | fail e =>
      exact ⟨.fail e, ProjectRel.cons_fail hstep,
        project_loop_step_fail catalog rules profile budget anchor requested
          tail acc ks e hstep⟩
    | exhausted =>
      exact ⟨.exhausted, ProjectRel.cons_exhausted hstep,
        project_loop_step_exhausted catalog rules profile budget anchor requested
          tail acc ks hstep⟩

/-- Successful `project_loop` outputs extend the initial context list at its
    tail, and the extended suffix has exactly the number of processed anchors. -/
theorem ProjectRel.ok_exists_suffix
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (profile : context.Profile) (budget : Option Std.Usize) :
    ∀ (rest : List (name.Name × Vec name.Name))
      (acc : Vec context.Context) (ks : Vec context.KeySet)
      (out : Vec context.Context) (ksOut : Vec context.KeySet),
      ProjectRel catalog rules profile budget rest acc ks (.ok (out, ksOut)) →
      ∃ suffix : List context.Context,
        out.val = acc.val ++ suffix ∧ suffix.length = rest.length := by
  intro rest
  induction rest with
  | nil =>
    intro acc ks out ksOut h
    cases h
    exact ⟨[], by simp, rfl⟩
  | cons p tail ih =>
    rcases p with ⟨anchor, requested⟩
    intro acc ks out ksOut h
    cases h with
    | cons_ok hstep hpush hrec =>
      rename_i ctx ks1 acc1
      rw [alloc.vec.Vec.push_eq_ok_iff] at hpush
      obtain ⟨suffix, hsuffix, hlen⟩ := ih _ _ out ksOut hrec
      refine ⟨ctx :: suffix, ?_, ?_⟩
      · rw [hsuffix, hpush]
        simp
      · simp [hlen]
/-- Any successful bounded iteration has a terminating `Runs` derivation. -/
private theorem iterate_ok_runs {α β : Type}
    (body : α → Result (ControlFlow α β)) :
    ∀ (k : Nat) (x : α) (y : β),
      iterate body k x = .ok y →
      ∃ n, n ≤ k ∧ Runs body x n (.ok y) := by
  intro k
  induction k with
  | zero =>
    intro x y h
    simp [iterate] at h
  | succ k ih =>
    intro x y h
    cases hb : body x with
    | fail e => simp [iterate, hb] at h
    | exhausted => simp [iterate, hb] at h
    | ok flow =>
      cases flow with
      | done z =>
        simp only [iterate, hb, Result.ok.injEq] at h
        subst h
        exact ⟨1, Nat.succ_le_succ (Nat.zero_le k), .done hb⟩
      | cont x' =>
        simp only [iterate, hb] at h
        obtain ⟨n, bound, run⟩ := ih x' y h
        exact ⟨n + 1, Nat.succ_le_succ bound, .cont hb run⟩

/-- A successful `project_loop` adds exactly one suffix entry per resolved
    anchor, appended after the initial accumulator. -/
theorem project_loop_ok_exists_suffix
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (profile : context.Profile) (budget : Option Std.Usize)
    (rest : List (name.Name × Vec name.Name))
    (acc out : Vec context.Context) (ks ksOut : Vec context.KeySet)
    (hroom : acc.val.length + rest.length < UScalarTy.Usize.size)
    (hloop : context.project_loop ⟨rest⟩ catalog rules profile budget acc ks =
      .ok (out, ksOut)) :
    ∃ suffix : List context.Context,
      out.val = acc.val ++ suffix ∧ suffix.length = rest.length := by
  obtain ⟨out', hrel, hloop'⟩ :=
    project_loop_total catalog rules profile budget rest acc ks hroom
  have heq : out' = .ok (out, ksOut) := by rw [← hloop', hloop]
  rw [heq] at hrel
  exact ProjectRel.ok_exists_suffix catalog rules profile budget rest acc ks out ksOut hrel

-- ------------------------------------------------------------------
-- Emitted-key safety and profile invariants

def EmittedSafe (profile : context.Profile)
    (out : Vec (context.Kind × name.Name × Vec context.Scope)) : Prop :=
  profile = context.Profile.GrantShaped →
    ∀ item ∈ out.val,
      item.1 = context.Kind.Allow ∧ item.2.2.val = []

theorem EmittedSafe.empty (profile : context.Profile) :
    EmittedSafe profile (alloc.vec.Vec.new
      (context.Kind × name.Name × Vec context.Scope)) := by
  intro _ item hmem
  simp at hmem

theorem EmittedSafe.push {profile : context.Profile}
    {out out' : Vec (context.Kind × name.Name × Vec context.Scope)}
    {item : context.Kind × name.Name × Vec context.Scope}
    (hout : EmittedSafe profile out)
    (hitem : profile = context.Profile.GrantShaped →
      item.1 = context.Kind.Allow ∧ item.2.2.val = [])
    (hpush : alloc.vec.Vec.push out item = .ok out') :
    EmittedSafe profile out' := by
  intro hprof
  have hout' := hout hprof
  have hitem' := hitem hprof
  rw [alloc.vec.Vec.push_eq_ok_iff] at hpush
  intro x hx
  have hval : out'.val = out.val ++ [item] := hpush
  rw [hval] at hx
  rcases List.mem_append.mp hx with hmem | hsingle
  · exact hout' x hmem
  · simp only [List.mem_singleton] at hsingle
    subst hsingle
    exact hitem'

private theorem bind_step {α β : Type} {r : Result α} {k : α → Result β} {y : β}
    (h : (r >>= k) = .ok y) : ∃ x, r = .ok x ∧ k x = .ok y := by
  cases r with
  | ok x => exact ⟨x, rfl, h⟩
  | fail e => simp at h
  | exhausted => simp at h

private theorem kind_eq_allow_true {k : context.Kind}
    (h : context.Kind.Insts.CoreCmpPartialEqKind.eq k context.Kind.Allow = .ok true) :
    k = context.Kind.Allow := by
  cases k <;> simp [context.Kind.Insts.CoreCmpPartialEqKind.eq, context.Kind.read_discriminant] at h ⊢

private theorem is_empty_true {α : Type} {v : Vec α}
    (h : alloc.vec.Vec.is_empty v = .ok true) : v.val = [] := by
  simpa using (alloc.vec.Vec.is_empty_eq_ok_true_iff.mp h)

private theorem project_key_loop5_body_safe
    (catalog : descriptor.Catalog) (key : name.Text) (profile : context.Profile)
    (cells : Vec context.Cell) (removed : Vec Bool)
    (out : Vec (context.Kind × name.Name × Vec context.Scope)) (idx : Std.Usize)
    {flow : ControlFlow
      (Vec (context.Kind × name.Name × Vec context.Scope) × Std.Usize)
      (Vec (context.Kind × name.Name × Vec context.Scope))}
    (hbody : context.project_key_loop5.body catalog key profile cells removed out idx =
      .ok flow)
    (hout : EmittedSafe profile out) :
    match flow with
    | .done out' => EmittedSafe profile out'
    | .cont state => EmittedSafe profile state.1 := by
  cases flow with
  | done out' =>
    intro hprof
    subst hprof
    have houtSafe := hout rfl
    have hpeq : context.Profile.Insts.CoreCmpPartialEqProfile.eq
        context.Profile.GrantShaped context.Profile.GrantShaped = .ok true := rfl
    by_cases hlt : idx < cells.len
    · simp only [context.project_key_loop5.body, hlt, ite_true, bind_ok,
        hpeq, alloc.vec.Vec.deref_eq] at hbody
      obtain ⟨b, hb, hbody⟩ := bind_step hbody
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hbody
        obtain ⟨c, hc, hbody⟩ := bind_step hbody
        obtain ⟨holes, hholes, hbody⟩ := bind_step hbody
        obtain ⟨b2, hb2, hbody⟩ := bind_step hbody
        cases b2 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hbody
          obtain ⟨idx1, _, hbody⟩ := bind_step hbody
          simp at hbody
        | true =>
          simp only [↓reduceIte] at hbody
          obtain ⟨b3, hb3, hbody⟩ := bind_step hbody
          cases b3 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hbody
            obtain ⟨idx1, _, hbody⟩ := bind_step hbody
            simp at hbody
          | true =>
            simp only [↓reduceIte] at hbody
            obtain ⟨n, hn, hbody⟩ := bind_step hbody
            obtain ⟨out1, hpush, hbody⟩ := bind_step hbody
            obtain ⟨idx1, _, hbody⟩ := bind_step hbody
            simp at hbody
      | true =>
        simp only [↓reduceIte] at hbody
        obtain ⟨idx1, _, hbody⟩ := bind_step hbody
        simp at hbody
    · simp only [context.project_key_loop5.body, hlt, ite_false, bind_ok,
        alloc.vec.Vec.deref_eq] at hbody
      simp at hbody
      subst out'
      exact houtSafe
  | cont state =>
    rcases state with ⟨out', idx'⟩
    intro hprof
    subst hprof
    have houtSafe := hout rfl
    have hpeq : context.Profile.Insts.CoreCmpPartialEqProfile.eq
        context.Profile.GrantShaped context.Profile.GrantShaped = .ok true := rfl
    by_cases hlt : idx < cells.len
    · simp only [context.project_key_loop5.body, hlt, ite_true, bind_ok,
        hpeq, alloc.vec.Vec.deref_eq] at hbody
      obtain ⟨b, hb, hbody⟩ := bind_step hbody
      cases b with
      | true =>
        simp only [↓reduceIte] at hbody
        obtain ⟨idx1, hidx1, hbody⟩ := bind_step hbody
        simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
        rw [← hbody.1]
        exact houtSafe
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hbody
        obtain ⟨c, hc, hbody⟩ := bind_step hbody
        obtain ⟨holes, hholes, hbody⟩ := bind_step hbody
        obtain ⟨b2, hb2, hbody⟩ := bind_step hbody
        cases b2 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hbody
          obtain ⟨idx1, hidx1, hbody⟩ := bind_step hbody
          simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
          rw [← hbody.1]
          exact houtSafe
        | true =>
          simp only [↓reduceIte] at hbody
          obtain ⟨b3, hb3, hbody⟩ := bind_step hbody
          cases b3 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hbody
            obtain ⟨idx1, hidx1, hbody⟩ := bind_step hbody
            simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
            rw [← hbody.1]
            exact houtSafe
          | true =>
            simp only [↓reduceIte] at hbody
            obtain ⟨n, hn, hbody⟩ := bind_step hbody
            obtain ⟨out1, hpush, hbody⟩ := bind_step hbody
            obtain ⟨idx1, hidx1, hbody⟩ := bind_step hbody
            simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
            rw [← hbody.1]
            have hkind : c.kind = context.Kind.Allow := kind_eq_allow_true hb2
            have hholes : holes.val = [] := is_empty_true hb3
            exact (EmittedSafe.push hout (by intro _; exact ⟨hkind, hholes⟩) hpush) rfl
    · simp only [context.project_key_loop5.body, hlt, ite_false, bind_ok,
        alloc.vec.Vec.deref_eq] at hbody
      simp at hbody

private theorem project_key_loop11_body_safe
    (catalog : descriptor.Catalog) (key : name.Text) (profile : context.Profile)
    (cells : Vec context.Cell) (removed : Vec Bool)
    (out : Vec (context.Kind × name.Name × Vec context.Scope)) (idx : Std.Usize)
    {flow : ControlFlow
      (Vec (context.Kind × name.Name × Vec context.Scope) × Std.Usize)
      (Vec (context.Kind × name.Name × Vec context.Scope))}
    (hbody : context.project_key_loop11.body catalog key profile cells removed out idx =
      .ok flow)
    (hout : EmittedSafe profile out) :
    match flow with
    | .done out' => EmittedSafe profile out'
    | .cont state => EmittedSafe profile state.1 := by
  cases flow with
  | done out' =>
    intro hprof
    subst hprof
    have houtSafe := hout rfl
    have hpeq : context.Profile.Insts.CoreCmpPartialEqProfile.eq
        context.Profile.GrantShaped context.Profile.GrantShaped = .ok true := rfl
    by_cases hlt : idx < cells.len
    · simp only [context.project_key_loop11.body, hlt, ite_true, bind_ok,
        hpeq, alloc.vec.Vec.deref_eq] at hbody
      obtain ⟨b, hb, hbody⟩ := bind_step hbody
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hbody
        obtain ⟨c, hc, hbody⟩ := bind_step hbody
        obtain ⟨holes, hholes, hbody⟩ := bind_step hbody
        obtain ⟨b2, hb2, hbody⟩ := bind_step hbody
        cases b2 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hbody
          obtain ⟨idx1, _, hbody⟩ := bind_step hbody
          simp at hbody
        | true =>
          simp only [↓reduceIte] at hbody
          obtain ⟨b3, hb3, hbody⟩ := bind_step hbody
          cases b3 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hbody
            obtain ⟨idx1, _, hbody⟩ := bind_step hbody
            simp at hbody
          | true =>
            simp only [↓reduceIte] at hbody
            obtain ⟨n, hn, hbody⟩ := bind_step hbody
            obtain ⟨out1, hpush, hbody⟩ := bind_step hbody
            obtain ⟨idx1, _, hbody⟩ := bind_step hbody
            simp at hbody
      | true =>
        simp only [↓reduceIte] at hbody
        obtain ⟨idx1, _, hbody⟩ := bind_step hbody
        simp at hbody
    · simp only [context.project_key_loop11.body, hlt, ite_false, bind_ok,
        alloc.vec.Vec.deref_eq] at hbody
      simp at hbody
      subst out'
      exact houtSafe
  | cont state =>
    rcases state with ⟨out', idx'⟩
    intro hprof
    subst hprof
    have houtSafe := hout rfl
    have hpeq : context.Profile.Insts.CoreCmpPartialEqProfile.eq
        context.Profile.GrantShaped context.Profile.GrantShaped = .ok true := rfl
    by_cases hlt : idx < cells.len
    · simp only [context.project_key_loop11.body, hlt, ite_true, bind_ok,
        hpeq, alloc.vec.Vec.deref_eq] at hbody
      obtain ⟨b, hb, hbody⟩ := bind_step hbody
      cases b with
      | true =>
        simp only [↓reduceIte] at hbody
        obtain ⟨idx1, hidx1, hbody⟩ := bind_step hbody
        simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
        rw [← hbody.1]
        exact houtSafe
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hbody
        obtain ⟨c, hc, hbody⟩ := bind_step hbody
        obtain ⟨holes, hholes, hbody⟩ := bind_step hbody
        obtain ⟨b2, hb2, hbody⟩ := bind_step hbody
        cases b2 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hbody
          obtain ⟨idx1, hidx1, hbody⟩ := bind_step hbody
          simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
          rw [← hbody.1]
          exact houtSafe
        | true =>
          simp only [↓reduceIte] at hbody
          obtain ⟨b3, hb3, hbody⟩ := bind_step hbody
          cases b3 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hbody
            obtain ⟨idx1, hidx1, hbody⟩ := bind_step hbody
            simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
            rw [← hbody.1]
            exact houtSafe
          | true =>
            simp only [↓reduceIte] at hbody
            obtain ⟨n, hn, hbody⟩ := bind_step hbody
            obtain ⟨out1, hpush, hbody⟩ := bind_step hbody
            obtain ⟨idx1, hidx1, hbody⟩ := bind_step hbody
            simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
            rw [← hbody.1]
            have hkind : c.kind = context.Kind.Allow := kind_eq_allow_true hb2
            have hholes : holes.val = [] := is_empty_true hb3
            exact (EmittedSafe.push hout (by intro _; exact ⟨hkind, hholes⟩) hpush) rfl
    · simp only [context.project_key_loop11.body, hlt, ite_false, bind_ok,
        alloc.vec.Vec.deref_eq] at hbody
      simp at hbody

private theorem runs_ok_safe {State Out : Type}
    (body : State → Result (ControlFlow State Out))
    (P : State → Prop) (Q : Out → Prop)
    (hstep : ∀ state flow, body state = .ok flow → P state →
      match flow with
      | .done out => Q out
      | .cont state' => P state')
    {n : Nat} {state : State} {r : Result Out} {out : Out}
    (run : Runs body state n r) (hr : r = .ok out) (hs : P state) : Q out := by
  revert out
  induction run with
  | done hb =>
    intro out hr
    injection hr with hy
    subst hy
    exact hstep _ _ hb hs
  | fail hb =>
    intro out hr
    simp at hr
  | cont hb rest ih =>
    intro out hr
    have hnext := hstep _ _ hb hs
    exact ih (by simpa using hnext) hr

theorem project_key_loop5_safe
    (catalog : descriptor.Catalog) (key : name.Text) (profile : context.Profile)
    (cells : Vec context.Cell) (removed : Vec Bool)
    (out : Vec (context.Kind × name.Name × Vec context.Scope)) (idx : Std.Usize)
    (out' : Vec (context.Kind × name.Name × Vec context.Scope))
    (hloop : context.project_key_loop5 catalog key profile cells removed out idx = .ok out')
    (hout : EmittedSafe profile out) : EmittedSafe profile out' := by
  let body : Vec (context.Kind × name.Name × Vec context.Scope) × Std.Usize →
      Result (ControlFlow (Vec (context.Kind × name.Name × Vec context.Scope) × Std.Usize)
        (Vec (context.Kind × name.Name × Vec context.Scope))) :=
    fun state => context.project_key_loop5.body catalog key profile cells removed state.1 state.2
  have hiter : iterate body (LoopBound.steps (out, idx)) (out, idx) = .ok out' := by
    simpa [body, context.project_key_loop5, loop] using hloop
  obtain ⟨n, _, run⟩ := iterate_ok_runs body (LoopBound.steps (out, idx)) (out, idx) out' hiter
  exact runs_ok_safe body (fun st => EmittedSafe profile st.1) (EmittedSafe profile)
    (fun state flow hb hs => by
      cases flow with
      | done out => exact project_key_loop5_body_safe catalog key profile cells removed state.1 state.2 hb hs
      | cont state' => exact project_key_loop5_body_safe catalog key profile cells removed state.1 state.2 hb hs)
    run rfl hout

theorem project_key_loop11_safe
    (catalog : descriptor.Catalog) (key : name.Text) (profile : context.Profile)
    (cells : Vec context.Cell) (removed : Vec Bool)
    (out : Vec (context.Kind × name.Name × Vec context.Scope)) (idx : Std.Usize)
    (out' : Vec (context.Kind × name.Name × Vec context.Scope))
    (hloop : context.project_key_loop11 catalog key profile cells removed out idx = .ok out')
    (hout : EmittedSafe profile out) : EmittedSafe profile out' := by
  let body : Vec (context.Kind × name.Name × Vec context.Scope) × Std.Usize →
      Result (ControlFlow (Vec (context.Kind × name.Name × Vec context.Scope) × Std.Usize)
        (Vec (context.Kind × name.Name × Vec context.Scope))) :=
    fun state => context.project_key_loop11.body catalog key profile cells removed state.1 state.2
  have hiter : iterate body (LoopBound.steps (out, idx)) (out, idx) = .ok out' := by
    simpa [body, context.project_key_loop11, loop] using hloop
  obtain ⟨n, _, run⟩ := iterate_ok_runs body (LoopBound.steps (out, idx)) (out, idx) out' hiter
  exact runs_ok_safe body (fun st => EmittedSafe profile st.1) (EmittedSafe profile)
    (fun state flow hb hs => by
      cases flow with
      | done out => exact project_key_loop11_body_safe catalog key profile cells removed state.1 state.2 hb hs
      | cont state' => exact project_key_loop11_body_safe catalog key profile cells removed state.1 state.2 hb hs)
    run rfl hout

theorem project_key_emitted_safe
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (key : name.Text)
    (anchor : name.Name) (profile : context.Profile) (budget : Option Std.Usize)
    (out : Vec (context.Kind × name.Name × Vec context.Scope)) (omitted : Bool)
    (hkey : context.project_key catalog rules key anchor profile budget = .ok (out, omitted)) :
    EmittedSafe profile out := by
  unfold context.project_key at hkey
  obtain ⟨ev, hev, hkey⟩ := bind_step hkey
  obtain ⟨root_kind, hkind, hkey⟩ := bind_step hkey
  obtain ⟨desc, hdesc, hkey⟩ := bind_step hkey
  cases budget with
  | none =>
    dsimp only at hkey
    obtain ⟨n, hn, hkey⟩ := bind_step hkey
    obtain ⟨names, hnames, hkey⟩ := bind_step hkey
    obtain ⟨iter, hiter, hkey⟩ := bind_step hkey
    obtain ⟨names1, hnames1, hkey⟩ := bind_step hkey
    obtain ⟨cells, hcells, hkey⟩ := bind_step hkey
    obtain ⟨cells1, hcells1, hkey⟩ := bind_step hkey
    obtain ⟨removed, hremoved, hkey⟩ := bind_step hkey
    obtain ⟨cr, hcr, hkey⟩ := bind_step hkey
    obtain ⟨out0, hloop, hkey⟩ := bind_step hkey
    simp only [Result.ok.injEq, Prod.mk.injEq] at hkey
    rw [← hkey.1]
    exact project_key_loop5_safe catalog key profile cr.1 cr.2
      (alloc.vec.Vec.new (context.Kind × name.Name × Vec context.Scope))
      (⟨0, by decide⟩ : Std.Usize) out0 hloop (EmittedSafe.empty profile)
  | some limit =>
    dsimp only at hkey
    split at hkey
    · simp only [Result.ok.injEq, Prod.mk.injEq] at hkey
      rw [← hkey.1]
      exact EmittedSafe.empty profile
    · obtain ⟨n, hn, hkey⟩ := bind_step hkey
      obtain ⟨names, hnames, hkey⟩ := bind_step hkey
      obtain ⟨iter, hiter, hkey⟩ := bind_step hkey
      obtain ⟨names1, hnames1, hkey⟩ := bind_step hkey
      obtain ⟨cells, hcells, hkey⟩ := bind_step hkey
      obtain ⟨cells1, hcells1, hkey⟩ := bind_step hkey
      obtain ⟨removed, hremoved, hkey⟩ := bind_step hkey
      obtain ⟨cr, hcr, hkey⟩ := bind_step hkey
      obtain ⟨out0, hloop, hkey⟩ := bind_step hkey
      simp only [Result.ok.injEq, Prod.mk.injEq] at hkey
      rw [← hkey.1]
      exact project_key_loop11_safe catalog key profile cr.1 cr.2
        (alloc.vec.Vec.new (context.Kind × name.Name × Vec context.Scope))
        (⟨0, by decide⟩ : Std.Usize) out0 hloop (EmittedSafe.empty profile)

-- ------------------------------------------------------------------
-- Claim-form safety and exact accumulation invariants

/-- Every accumulated claim form has kind Allow and no holes. -/
def FormsSafe (forms : Vec (context.Scope × context.Kind × Vec context.Scope)) : Prop :=
  ∀ f ∈ forms.val, f.2.1 = context.Kind.Allow ∧ f.2.2.val = []

/-- Every emitted claim group has kind Allow and no holes. -/
def GroupsSafe (claims : Vec context.Group) : Prop :=
  ∀ g ∈ claims.val, g.kind = context.Kind.Allow ∧ g.holes.val = []

theorem FormsSafe.empty :
    FormsSafe (alloc.vec.Vec.new (context.Scope × context.Kind × Vec context.Scope)) := by
  intro f hmem
  simp at hmem

theorem GroupsSafe.empty :
    GroupsSafe (alloc.vec.Vec.new context.Group) := by
  intro g hmem
  simp at hmem

theorem FormsSafe.push {forms forms' : Vec (context.Scope × context.Kind × Vec context.Scope)}
    {item : context.Scope × context.Kind × Vec context.Scope}
    (hf : FormsSafe forms)
    (hitem : item.2.1 = context.Kind.Allow ∧ item.2.2.val = [])
    (hp : alloc.vec.Vec.push forms item = .ok forms') :
    FormsSafe forms' := by
  rw [alloc.vec.Vec.push_eq_ok_iff] at hp
  intro f hfmem
  rw [hp] at hfmem
  rcases List.mem_append.mp hfmem with hmem | hsingle
  · exact hf f hmem
  · simp only [List.mem_singleton] at hsingle
    subst hsingle
    exact hitem

theorem GroupsSafe.push {claims claims' : Vec context.Group} {g : context.Group}
    (hc : GroupsSafe claims)
    (hg : g.kind = context.Kind.Allow ∧ g.holes.val = [])
    (hp : alloc.vec.Vec.push claims g = .ok claims') :
    GroupsSafe claims' := by
  rw [alloc.vec.Vec.push_eq_ok_iff] at hp
  intro h hmem
  rw [hp] at hmem
  rcases List.mem_append.mp hmem with hmem | hsingle
  · exact hc h hmem
  · simp only [List.mem_singleton] at hsingle
    subst hsingle
    exact hg

theorem scopeClone_eq_self (s : context.Scope) :
    context.Scope.Insts.CoreCloneClone.clone s = .ok s := by
  cases s with
  | Root => rfl
  | Resource n => simp [context.Scope.Insts.CoreCloneClone.clone, AuthzProof.nameClone n]
  | Collection n => simp [context.Scope.Insts.CoreCloneClone.clone, AuthzProof.nameClone n]

theorem scopeVecClone_eq_self (v : Vec context.Scope) :
    alloc.vec.CloneVec.clone context.Scope.Insts.CoreCloneClone v = .ok v :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun x _ => scopeClone_eq_self x)

private theorem done_pair_inv {State α β : Type} {a : α} {b : β} {res : α × β}
    (h : (Result.ok (ControlFlow.done (a, b)) : Result (ControlFlow State (α × β))) =
      Result.ok (ControlFlow.done res)) :
    res = (a, b) := by
  injection h with hc
  injection hc with hp
  exact hp.symm

private theorem add_form_loop_body_safe
    (forms : Vec (context.Scope × context.Kind × Vec context.Scope))
    (formKeys : Vec (Vec name.Text))
    (scope : context.Scope) (kind : context.Kind) (holes : Vec context.Scope)
    (key : name.Text) (i : Std.Usize)
    {flow : ControlFlow Std.Usize
      (Vec (context.Scope × context.Kind × Vec context.Scope) × Vec (Vec name.Text))}
    (hbody : context.add_form_loop.body forms formKeys scope kind holes key i = .ok flow)
    (hforms : FormsSafe forms)
    (hitem : kind = context.Kind.Allow ∧ holes.val = []) :
    (∀ res, flow = .done res → FormsSafe res.1) ∧
    (∀ i', flow = .cont i' → FormsSafe forms) := by
  constructor
  · intro res hflow
    rw [hflow] at hbody
    simp only [context.add_form_loop.body, alloc.vec.Vec.deref_eq] at hbody
    by_cases hlt : i < forms.len
    · simp only [hlt, ite_true] at hbody
      obtain ⟨entry, hentry, hbody⟩ := bind_step hbody
      rcases entry with ⟨s, k, v⟩
      obtain ⟨b, hb, hbody⟩ := bind_step hbody
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hbody
        obtain ⟨i2, _, hbody⟩ := bind_step hbody
        simp at hbody
      | true =>
        simp only [↓reduceIte] at hbody
        obtain ⟨b1, hb1, hbody⟩ := bind_step hbody
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hbody
          obtain ⟨i2, _, hbody⟩ := bind_step hbody
          simp at hbody
        | true =>
          simp only [↓reduceIte] at hbody
          obtain ⟨b2, hb2, hbody⟩ := bind_step hbody
          cases b2 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hbody
            obtain ⟨i2, _, hbody⟩ := bind_step hbody
            simp at hbody
          | true =>
            simp only [↓reduceIte] at hbody
            obtain ⟨v1, hv1, hbody⟩ := bind_step hbody
            obtain ⟨b3, hb3, hbody⟩ := bind_step hbody
            cases b3 with
            | true =>
              simp only [↓reduceIte] at hbody
              have hres := done_pair_inv hbody
              rw [hres]
              simpa using hforms
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hbody
              obtain ⟨pair, hpair, hbody⟩ := bind_step hbody
              rcases pair with ⟨v2, imr⟩
              obtain ⟨t, ht, hbody⟩ := bind_step hbody
              obtain ⟨v3, hv3, hbody⟩ := bind_step hbody
              have hres := done_pair_inv hbody
              rw [hres]
              simpa using hforms
    · simp only [hlt, ite_false] at hbody
      obtain ⟨forms1, hpush, hbody⟩ := bind_step hbody
      obtain ⟨t, ht, hbody⟩ := bind_step hbody
      obtain ⟨list, hlist, hbody⟩ := bind_step hbody
      obtain ⟨formKeys1, hfk, hbody⟩ := bind_step hbody
      have hres := done_pair_inv hbody
      rw [hres]
      exact FormsSafe.push hforms hitem hpush
  · intro i' _
    exact hforms

private theorem add_form_loop_safe
    (forms : Vec (context.Scope × context.Kind × Vec context.Scope))
    (formKeys : Vec (Vec name.Text))
    (scope : context.Scope) (kind : context.Kind) (holes : Vec context.Scope)
    (key : name.Text) (i : Std.Usize)
    (forms' : Vec (context.Scope × context.Kind × Vec context.Scope))
    (formKeys' : Vec (Vec name.Text))
    (hloop : context.add_form_loop forms formKeys scope kind holes key i = .ok (forms', formKeys'))
    (hforms : FormsSafe forms)
    (hitem : kind = context.Kind.Allow ∧ holes.val = []) :
    FormsSafe forms' := by
  let body : Std.Usize → Result (ControlFlow Std.Usize
      (Vec (context.Scope × context.Kind × Vec context.Scope) × Vec (Vec name.Text))) :=
    fun j => context.add_form_loop.body forms formKeys scope kind holes key j
  have hiter : iterate body (LoopBound.steps i) i = .ok (forms', formKeys') := by
    simpa [body, context.add_form_loop, loop] using hloop
  obtain ⟨n, _, run⟩ := iterate_ok_runs body (LoopBound.steps i) i (forms', formKeys') hiter
  exact runs_ok_safe body (fun _ => FormsSafe forms) (fun res => FormsSafe res.1)
    (fun state flow hb hs => by
      cases flow with
      | done res => exact (add_form_loop_body_safe forms formKeys scope kind holes key state hb hs hitem).1 res rfl
      | cont i' => exact (add_form_loop_body_safe forms formKeys scope kind holes key state hb hs hitem).2 i' rfl)
    run rfl hforms

theorem add_form_preserves_forms_safe
    (forms : Vec (context.Scope × context.Kind × Vec context.Scope))
    (formKeys : Vec (Vec name.Text))
    (scope : context.Scope) (kind : context.Kind) (holes : Vec context.Scope)
    (key : name.Text) (forms' : Vec (context.Scope × context.Kind × Vec context.Scope))
    (formKeys' : Vec (Vec name.Text))
    (hadd : context.add_form forms formKeys scope kind holes key = .ok (forms', formKeys'))
    (hforms : FormsSafe forms)
    (hitem : kind = context.Kind.Allow ∧ holes.val = []) :
    FormsSafe forms' :=
  add_form_loop_safe forms formKeys scope kind holes key (⟨0, by decide⟩) forms' formKeys' hadd hforms hitem

/-- All remaining entries of a projected-key result are Allow claims with no
    holes (the `GrantShaped` emitted shape). -/
def ProjectedListSafe (l : List (context.Kind × name.Name × Vec context.Scope)) : Prop :=
  ∀ t ∈ l, t.1 = context.Kind.Allow ∧ t.2.2.val = []

private theorem project_context_loop0_loop0_body_safe
    (catalog : descriptor.Catalog) (name1 : name.Text)
    (iter : core.slice.iter.Iter (context.Kind × name.Name × Vec context.Scope))
    (forms : Vec (context.Scope × context.Kind × Vec context.Scope))
    (formKeys : Vec (Vec name.Text))
    {flow : ControlFlow
      (core.slice.iter.Iter (context.Kind × name.Name × Vec context.Scope) ×
        Vec (context.Scope × context.Kind × Vec context.Scope) × Vec (Vec name.Text))
      (Vec (context.Scope × context.Kind × Vec context.Scope) × Vec (Vec name.Text))}
    (hbody : context.project_context_loop0_loop0.body catalog name1 iter forms formKeys =
      .ok flow)
    (hsafe : FormsSafe forms ∧ ProjectedListSafe iter.remaining) :
    (∀ res, flow = .done res → FormsSafe res.1) ∧
    (∀ st, flow = .cont st →
      FormsSafe st.2.1 ∧ ProjectedListSafe st.1.remaining) := by
  constructor
  · intro res hflow
    rw [hflow] at hbody
    cases iter with
    | mk remaining =>
      cases remaining with
      | nil =>
        simp only [context.project_context_loop0_loop0.body,
          IteratorSliceIter.next_nil] at hbody
        have hres := done_pair_inv hbody
        rw [hres]
        exact hsafe.1
      | cons t tail =>
        rcases t with ⟨kind, scope, holes⟩
        simp only [context.project_context_loop0_loop0.body,
          IteratorSliceIter.next_cons, bind_ok] at hbody
        obtain ⟨shape, hshape, hbody⟩ := bind_step hbody
        obtain ⟨v, hclone, hbody⟩ := bind_step hbody
        obtain ⟨pair, hadd, hbody⟩ := bind_step hbody
        rcases pair with ⟨forms1, fk1⟩
        simp at hbody
  · intro st hflow
    rw [hflow] at hbody
    cases iter with
    | mk remaining =>
      cases remaining with
      | nil =>
        simp only [context.project_context_loop0_loop0.body,
          IteratorSliceIter.next_nil] at hbody
        simp at hbody
      | cons t tail =>
        rcases t with ⟨kind, scope, holes⟩
        simp only [context.project_context_loop0_loop0.body,
          IteratorSliceIter.next_cons, bind_ok] at hbody
        obtain ⟨shape, hshape, hbody⟩ := bind_step hbody
        obtain ⟨v, hclone, hbody⟩ := bind_step hbody
        obtain ⟨pair, hadd, hbody⟩ := bind_step hbody
        rcases pair with ⟨forms1, fk1⟩
        simp only [Result.ok.injEq, ControlFlow.cont.injEq] at hbody
        have ht := hsafe.2 (kind, scope, holes) List.mem_cons_self
        have htail : ProjectedListSafe tail := by
          intro x hx
          exact hsafe.2 x (List.mem_cons_of_mem _ hx)
        have hv : v = holes := by
          have hcloneSelf := scopeVecClone_eq_self holes
          rw [hcloneSelf] at hclone
          injection hclone with hv
          exact hv.symm
        have hforms1 : FormsSafe forms1 := by
          apply add_form_preserves_forms_safe forms formKeys shape kind v name1
            forms1 fk1 hadd hsafe.1
          exact ⟨ht.1, by rw [hv]; exact ht.2⟩
        -- derive st equality
        subst st
        exact ⟨hforms1, htail⟩

theorem project_context_loop0_loop0_safe
    (iter : core.slice.iter.Iter (context.Kind × name.Name × Vec context.Scope))
    (catalog : descriptor.Catalog)
    (forms : Vec (context.Scope × context.Kind × Vec context.Scope))
    (formKeys : Vec (Vec name.Text)) (name1 : name.Text)
    (forms' : Vec (context.Scope × context.Kind × Vec context.Scope))
    (formKeys' : Vec (Vec name.Text))
    (hloop : context.project_context_loop0_loop0 iter catalog forms formKeys name1 =
      .ok (forms', formKeys'))
    (hsafe : FormsSafe forms ∧ ProjectedListSafe iter.remaining) :
    FormsSafe forms' := by
  let State := core.slice.iter.Iter (context.Kind × name.Name × Vec context.Scope) ×
    Vec (context.Scope × context.Kind × Vec context.Scope) × Vec (Vec name.Text)
  let body : State → Result (ControlFlow State
      (Vec (context.Scope × context.Kind × Vec context.Scope) × Vec (Vec name.Text))) :=
    fun st => context.project_context_loop0_loop0.body catalog name1 st.1 st.2.1 st.2.2
  have hiter : iterate body (LoopBound.steps (iter, forms, formKeys)) (iter, forms, formKeys) =
      .ok (forms', formKeys') := by
    simpa [body, State, context.project_context_loop0_loop0, loop] using hloop
  obtain ⟨n, _, run⟩ :=
    iterate_ok_runs body (LoopBound.steps (iter, forms, formKeys)) (iter, forms, formKeys)
      (forms', formKeys') hiter
  exact runs_ok_safe body
    (fun st => FormsSafe st.2.1 ∧ ProjectedListSafe st.1.remaining)
    (fun res => FormsSafe res.1)
    (fun state flow hb hs => by
      cases flow with
      | done res =>
        exact (project_context_loop0_loop0_body_safe catalog name1 state.1 state.2.1 state.2.2
          hb hs).1 res rfl
      | cont st =>
        exact (project_context_loop0_loop0_body_safe catalog name1 state.1 state.2.1 state.2.2
          hb hs).2 st rfl)
    run rfl hsafe

private theorem project_context_loop0_body_cons_cont
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (anchor : name.Name) (profile : context.Profile) (budget : Option Std.Usize)
    (hprof : profile = context.Profile.GrantShaped)
    (key : descriptor.Key) (tail : List descriptor.Key)
    (forms : Vec (context.Scope × context.Kind × Vec context.Scope))
    (formKeys : Vec (Vec name.Text)) (omitted : Bool)
    {flow : ControlFlow
      (core.slice.iter.Iter descriptor.Key ×
        Vec (context.Scope × context.Kind × Vec context.Scope) ×
          Vec (Vec name.Text) × Bool)
      (Vec (context.Scope × context.Kind × Vec context.Scope) ×
        Vec (Vec name.Text) × Bool)}
    (hbody : context.project_context_loop0.body catalog rules anchor profile budget
      (⟨key :: tail⟩ : core.slice.iter.Iter descriptor.Key)
      forms formKeys omitted = .ok flow)
    (hforms : FormsSafe forms) :
    ∃ st, flow = .cont st ∧ FormsSafe st.2.1 := by
  simp only [context.project_context_loop0.body, IteratorSliceIter.next_cons,
    bind_ok, alloc.vec.Vec.deref_eq] at hbody
  obtain ⟨b, hb, hbody⟩ := bind_step hbody
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hbody
    simp only [Result.ok.injEq] at hbody
    exact ⟨⟨⟨tail⟩, forms, formKeys, omitted⟩, hbody.symm, hforms⟩
  | true =>
    simp only [↓reduceIte] at hbody
    obtain ⟨b1, hb1, hbody⟩ := bind_step hbody
    cases b1 with
    | true =>
      simp only [↓reduceIte] at hbody
      simp only [Result.ok.injEq] at hbody
      exact ⟨⟨⟨tail⟩, forms, formKeys, omitted⟩, hbody.symm, hforms⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbody
      obtain ⟨pair, hpk, hbody⟩ := bind_step hbody
      rcases pair with ⟨projected, key_omitted⟩
      have transition : ∀ (flag : Bool),
          (do
            let iter2 ← core.slice.Slice.iter projected
            let x ← context.project_context_loop0_loop0 iter2 catalog forms formKeys
              key.permission.key
            Result.ok (ControlFlow.cont ((⟨tail⟩ : core.slice.iter.Iter descriptor.Key),
              x.fst, x.snd, flag))) = Result.ok flow →
          ∃ st, flow = .cont st ∧ FormsSafe st.2.1 := by
        intro flag hb
        obtain ⟨iter2, hiter2, hb⟩ := bind_step hb
        obtain ⟨resPair, hloop0, hb⟩ := bind_step hb
        rcases resPair with ⟨forms1, fk1⟩
        simp only [Result.ok.injEq] at hb
        have hiterEq : iter2 = ⟨projected.val⟩ := by
          simpa [core.slice.Slice.iter, alloc.vec.Vec.deref_eq] using hiter2.symm
        rw [hiterEq] at hloop0
        have hem := project_key_emitted_safe catalog rules key.permission.key anchor
          profile budget projected key_omitted hpk
        have hprojList : ProjectedListSafe projected.val := hem hprof
        have hforms1 : FormsSafe forms1 :=
          project_context_loop0_loop0_safe ⟨projected.val⟩ catalog forms formKeys
            key.permission.key forms1 fk1 hloop0 ⟨hforms, hprojList⟩
        exact ⟨_, hb.symm, hforms1⟩
      cases omitted with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hbody
        exact transition key_omitted hbody
      | true =>
        simp only [↓reduceIte] at hbody
        exact transition true hbody

private theorem project_context_loop0_body_safe
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (anchor : name.Name) (profile : context.Profile) (budget : Option Std.Usize)
    (hprof : profile = context.Profile.GrantShaped)
    (iter : core.slice.iter.Iter descriptor.Key)
    (forms : Vec (context.Scope × context.Kind × Vec context.Scope))
    (formKeys : Vec (Vec name.Text)) (omitted : Bool)
    {flow : ControlFlow
      (core.slice.iter.Iter descriptor.Key ×
        Vec (context.Scope × context.Kind × Vec context.Scope) ×
          Vec (Vec name.Text) × Bool)
      (Vec (context.Scope × context.Kind × Vec context.Scope) ×
        Vec (Vec name.Text) × Bool)}
    (hbody : context.project_context_loop0.body catalog rules anchor profile budget
      iter forms formKeys omitted = .ok flow)
    (hforms : FormsSafe forms) :
    (∀ res, flow = .done res → FormsSafe res.1) ∧
    (∀ st, flow = .cont st → FormsSafe st.2.1) := by
  constructor
  · intro res hflow
    rw [hflow] at hbody
    cases iter with
    | mk remaining =>
      cases remaining with
      | nil =>
        simp only [context.project_context_loop0.body,
          IteratorSliceIter.next_nil, bind_ok] at hbody
        have hres := done_pair_inv hbody
        rw [hres]
        exact hforms
      | cons key tail =>
        obtain ⟨st, hcontEq, _⟩ :=
          project_context_loop0_body_cons_cont catalog rules anchor profile budget hprof
            key tail forms formKeys omitted hbody hforms
        cases hcontEq
  · intro st hflow
    rw [hflow] at hbody
    cases iter with
    | mk remaining =>
      cases remaining with
      | nil =>
        simp only [context.project_context_loop0.body,
          IteratorSliceIter.next_nil, bind_ok] at hbody
        simp at hbody
      | cons key tail =>
        obtain ⟨st', hcontEq, hsafe'⟩ :=
          project_context_loop0_body_cons_cont catalog rules anchor profile budget hprof
            key tail forms formKeys omitted hbody hforms
        injection hcontEq with hEq
        subst hEq
        exact hsafe'

theorem project_context_loop0_safe
    (iter : core.slice.iter.Iter descriptor.Key)
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (anchor : name.Name) (profile : context.Profile) (budget : Option Std.Usize)
    (hprof : profile = context.Profile.GrantShaped)
    (forms : Vec (context.Scope × context.Kind × Vec context.Scope))
    (formKeys : Vec (Vec name.Text)) (omitted : Bool)
    (forms' : Vec (context.Scope × context.Kind × Vec context.Scope))
    (formKeys' : Vec (Vec name.Text)) (omitted' : Bool)
    (hloop : context.project_context_loop0 iter catalog rules anchor profile budget
      forms formKeys omitted = .ok (forms', formKeys', omitted'))
    (hforms : FormsSafe forms) :
    FormsSafe forms' := by
  let State := core.slice.iter.Iter descriptor.Key ×
    Vec (context.Scope × context.Kind × Vec context.Scope) ×
      Vec (Vec name.Text) × Bool
  let body : State → Result (ControlFlow State
      (Vec (context.Scope × context.Kind × Vec context.Scope) ×
        Vec (Vec name.Text) × Bool)) :=
    fun st => context.project_context_loop0.body catalog rules anchor profile budget
      st.1 st.2.1 st.2.2.1 st.2.2.2
  have hiter : iterate body (LoopBound.steps (iter, forms, formKeys, omitted))
      (iter, forms, formKeys, omitted) = .ok (forms', formKeys', omitted') := by
    simpa [body, State, context.project_context_loop0, loop] using hloop
  obtain ⟨n, _, run⟩ :=
    iterate_ok_runs body (LoopBound.steps (iter, forms, formKeys, omitted))
      (iter, forms, formKeys, omitted) (forms', formKeys', omitted') hiter
  exact runs_ok_safe body (fun st => FormsSafe st.2.1) (fun res => FormsSafe res.1)
    (fun state flow hb hs => by
      cases flow with
      | done res =>
        exact (project_context_loop0_body_safe catalog rules anchor profile budget hprof
          state.1 state.2.1 state.2.2.1 state.2.2.2 hb hs).1 res rfl
      | cont st =>
        exact (project_context_loop0_body_safe catalog rules anchor profile budget hprof
          state.1 state.2.1 state.2.2.1 state.2.2.2 hb hs).2 st rfl)
    run rfl hforms

private theorem project_context_loop1_body_cont_of_lt
    (forms : Vec (context.Scope × context.Kind × Vec context.Scope))
    (formKeys : Vec (Vec name.Text))
    (keySets : Vec context.KeySet) (claims : Vec context.Group) (i : Std.Usize)
    (hlt : i < forms.len)
    {flow : ControlFlow
      (Vec context.KeySet × Vec context.Group × Std.Usize)
      (Vec context.KeySet × Vec context.Group)}
    (hbody : context.project_context_loop1.body forms formKeys keySets claims i =
      .ok flow)
    (hforms : FormsSafe forms) (hclaims : GroupsSafe claims) :
    ∃ st, flow = .cont st ∧ GroupsSafe st.2.1 := by
  simp only [context.project_context_loop1.body, hlt, ite_true,
    alloc.vec.Vec.deref_eq] at hbody
  obtain ⟨v, hv, hbody⟩ := bind_step hbody
  obtain ⟨keys, hkeys, hbody⟩ := bind_step hbody
  obtain ⟨keys1, hkeys1, hbody⟩ := bind_step hbody
  obtain ⟨setPair, hset, hbody⟩ := bind_step hbody
  rcases setPair with ⟨setId, keySets1⟩
  obtain ⟨formEntry, hformIdx, hbody⟩ := bind_step hbody
  rcases formEntry with ⟨s1, k, v1⟩
  obtain ⟨s2, hs2, hbody⟩ := bind_step hbody
  obtain ⟨v2, hv2, hbody⟩ := bind_step hbody
  obtain ⟨claims1, hpush, hbody⟩ := bind_step hbody
  obtain ⟨i2, hi2, hbody⟩ := bind_step hbody
  simp only [Result.ok.injEq] at hbody
  have hSliceIdx : forms.deref.index_usize i = .ok (s1, k, v1) := by
    simpa [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq] using hformIdx
  obtain ⟨hfi, hformEq⟩ := Slice.index_usize_eq_ok_iff.mp hSliceIdx
  have hmem : (s1, k, v1) ∈ forms.val := by
    have := List.getElem_mem hfi
    rw [hformEq] at this
    exact this
  have hsafeForm := hforms (s1, k, v1) hmem
  have hv2eq : v2 = v1 := by
    have hself := scopeVecClone_eq_self v1
    rw [hself] at hv2
    injection hv2 with hvEq
    exact hvEq.symm
  have hgroup : ({ scope := s2, key_set := setId, kind := k, holes := v2 } :
      context.Group).kind = context.Kind.Allow ∧
      ({ scope := s2, key_set := setId, kind := k, holes := v2 } :
      context.Group).holes.val = [] := by
    exact ⟨hsafeForm.1, by rw [hv2eq]; exact hsafeForm.2⟩
  have hclaims1 : GroupsSafe claims1 := GroupsSafe.push hclaims hgroup hpush
  exact ⟨_, hbody.symm, hclaims1⟩

private theorem project_context_loop1_body_safe
    (forms : Vec (context.Scope × context.Kind × Vec context.Scope))
    (formKeys : Vec (Vec name.Text))
    (keySets : Vec context.KeySet) (claims : Vec context.Group) (i : Std.Usize)
    {flow : ControlFlow
      (Vec context.KeySet × Vec context.Group × Std.Usize)
      (Vec context.KeySet × Vec context.Group)}
    (hbody : context.project_context_loop1.body forms formKeys keySets claims i =
      .ok flow)
    (hforms : FormsSafe forms) (hclaims : GroupsSafe claims) :
    (∀ res, flow = .done res → GroupsSafe res.2) ∧
    (∀ st, flow = .cont st → GroupsSafe st.2.1) := by
  constructor
  · intro res hflow
    rw [hflow] at hbody
    by_cases hlt : i < forms.len
    · obtain ⟨st, hcontEq, _⟩ :=
        project_context_loop1_body_cont_of_lt forms formKeys keySets claims i hlt
          hbody hforms hclaims
      cases hcontEq
    · simp only [context.project_context_loop1.body, hlt, ite_false] at hbody
      have hres := done_pair_inv hbody
      rw [hres]
      exact hclaims
  · intro st hflow
    rw [hflow] at hbody
    by_cases hlt : i < forms.len
    · obtain ⟨st', hcontEq, hsafe'⟩ :=
        project_context_loop1_body_cont_of_lt forms formKeys keySets claims i hlt
          hbody hforms hclaims
      injection hcontEq with hEq
      subst hEq
      exact hsafe'
    · simp only [context.project_context_loop1.body, hlt, ite_false] at hbody
      simp at hbody

theorem project_context_loop1_safe
    (keySets : Vec context.KeySet) (claims : Vec context.Group)
    (forms : Vec (context.Scope × context.Kind × Vec context.Scope))
    (formKeys : Vec (Vec name.Text)) (i : Std.Usize)
    (keySets' : Vec context.KeySet) (claims' : Vec context.Group)
    (hloop : context.project_context_loop1 keySets claims forms formKeys i =
      .ok (keySets', claims'))
    (hforms : FormsSafe forms) (hclaims : GroupsSafe claims) :
    GroupsSafe claims' := by
  let State := Vec context.KeySet × Vec context.Group × Std.Usize
  let body : State → Result (ControlFlow State (Vec context.KeySet × Vec context.Group)) :=
    fun st => context.project_context_loop1.body forms formKeys st.1 st.2.1 st.2.2
  have hiter : iterate body (LoopBound.steps (keySets, claims, i))
      (keySets, claims, i) = .ok (keySets', claims') := by
    simpa [body, State, context.project_context_loop1, loop] using hloop
  obtain ⟨n, _, run⟩ :=
    iterate_ok_runs body (LoopBound.steps (keySets, claims, i))
      (keySets, claims, i) (keySets', claims') hiter
  exact runs_ok_safe body (fun st => GroupsSafe st.2.1) (fun res => GroupsSafe res.2)
    (fun state flow hb hs => by
      cases flow with
      | done res =>
        exact (project_context_loop1_body_safe forms formKeys state.1 state.2.1 state.2.2
          hb hforms hs).1 res rfl
      | cont st =>
        exact (project_context_loop1_body_safe forms formKeys state.1 state.2.1 state.2.2
          hb hforms hs).2 st rfl)
    run rfl hclaims

theorem project_context_output_invariants
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (anchor : name.Name) (requested : Slice name.Name)
    (profile : context.Profile) (budget : Option Std.Usize)
    (keySets : Vec context.KeySet) (ctx : context.Context)
    (keySets' : Vec context.KeySet)
    (hprof : profile = context.Profile.GrantShaped)
    (hctx : context.project_context catalog rules anchor requested profile budget keySets =
      .ok (ctx, keySets')) :
    ctx.anchor = anchor ∧
    ctx.requested_anchors.val = requested.val ∧
    GroupsSafe ctx.claims := by
  unfold context.project_context at hctx
  obtain ⟨s, hkeys, hctx⟩ := bind_step hctx
  obtain ⟨iter, hiter, hctx⟩ := bind_step hctx
  obtain ⟨formsRes, hloop0, hctx⟩ := bind_step hctx
  rcases formsRes with ⟨forms, formKeys, omitted⟩
  obtain ⟨ksPair, hloop1, hctx⟩ := bind_step hctx
  rcases ksPair with ⟨keySets1, claims⟩
  obtain ⟨n, hClone, hctx⟩ := bind_step hctx
  obtain ⟨v, hToVec, hctx⟩ := bind_step hctx
  -- analyze final assembly equality
  have hforms : FormsSafe forms :=
    project_context_loop0_safe iter catalog rules anchor profile budget hprof
      (alloc.vec.Vec.new (context.Scope × context.Kind × Vec context.Scope))
      (alloc.vec.Vec.new (Vec name.Text)) false forms formKeys omitted
      hloop0 FormsSafe.empty
  have hclaims : GroupsSafe claims :=
    project_context_loop1_safe keySets (alloc.vec.Vec.new context.Group)
      forms formKeys (⟨0, by decide⟩ : Std.Usize) keySets1 claims
      hloop1 hforms GroupsSafe.empty
  have hCloneEq : n = anchor := by
    have hself := AuthzProof.nameClone anchor
    rw [hself] at hClone
    injection hClone with hn
    exact hn.symm
  have hToVecEq : v.val = requested.val := by
    have hself : alloc.slice.Slice.to_vec name.Name.Insts.CoreCloneClone requested =
        .ok requested :=
      alloc.slice.Slice.to_vec_eq_self_iff.mpr (fun x _ => AuthzProof.nameClone x)
    rw [hself] at hToVec
    injection hToVec with hv
    exact congrArg Slice.val hv.symm
  -- split final pair equality
  simp only [Result.ok.injEq, Prod.mk.injEq] at hctx
  rcases hctx with ⟨hrecord, _hks⟩
  -- hrecord : ({...}, keySets1) = (ctx, keySets')? Actually top pair split gives ...
  -- Extract record fields from hrecord
  have hctxEq : ctx =
      { anchor := n, requested_anchors := v, claims := claims,
        descendants_omitted := omitted } := by
    exact hrecord.symm
  rw [hctxEq]
  exact ⟨hCloneEq, hToVecEq, hclaims⟩

-- ------------------------------------------------------------------
-- Response decoder integration and validation

theorem decode_response_protobuf_too_large (input : Slice Std.U8)
    (hbig : 4194304 < input.val.length) :
    context.decode_response_protobuf input =
      .ok (.Err context.ContextError.TooLarge) := by
  unfold context.decode_response_protobuf
  have hgt : Slice.len input > (⟨4194304, by decide⟩ : Std.Usize) := hbig
  rw [ite_eq_left hgt]

theorem decode_response_protobuf_wire_malformed (input : Slice Std.U8)
    (fieldsReason : wire.Error)
    (hsize : input.val.length ≤ 4194304)
    (hwire : wire.decode input wire.Frame.Message = .ok (.Err fieldsReason)) :
    context.decode_response_protobuf input =
      .ok (.Err context.ContextError.MalformedWire) := by
  unfold context.decode_response_protobuf
  have hnot : ¬ (Slice.len input > (⟨4194304, by decide⟩ : Std.Usize)) := by
    show ¬ (4194304 < input.val.length)
    omega
  simp only [hnot, ite_false, hwire, bind_ok]

private theorem fromEmptyStr
    {h1 : ([] : List Nat).length < UScalarTy.Usize.size}
    {h2 : ∀ x ∈ ([] : List Nat), x < 256} :
    name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes [] h1 h2) =
      .ok (alloc.vec.Vec.new Std.U8) := rfl

theorem decode_response_protobuf_unknown_profile
    (input : Slice Std.U8) (fields : Vec wire.Field)
    (o1 o2 o3 o4 : Option name.Text) (ts : freshness.Timestamp)
    (hsize : input.val.length ≤ 4194304)
    (hwire : wire.decode input wire.Frame.Message = .ok (.Ok fields))
    (h1 : context.decode_string fields (⟨1, by decide⟩ : Std.U32) = .ok (.Ok o1))
    (h2 : context.decode_string fields (⟨2, by decide⟩ : Std.U32) = .ok (.Ok o2))
    (h3 : context.decode_string fields (⟨3, by decide⟩ : Std.U32) = .ok (.Ok o3))
    (h4 : context.decode_string fields (⟨4, by decide⟩ : Std.U32) = .ok (.Ok o4))
    (h5 : context.decode_timestamp_field fields = .ok (.Ok ts))
    (h6 : context.decode_varint fields (⟨6, by decide⟩ : Std.U32) = .ok (.Ok none)) :
    context.decode_response_protobuf input =
      .ok (.Err context.ContextError.UnknownProfile) := by
  unfold context.decode_response_protobuf
  have hnot : ¬ (Slice.len input > (⟨4194304, by decide⟩ : Std.Usize)) := by
    show ¬ (4194304 < input.val.length)
    omega
  simp only [hnot, ite_false, hwire, bind_ok, alloc.vec.Vec.deref_eq,
    h1, h2, h3, h4, h5, h6, core.result.Result.Insts.CoreOpsTry.branch,
    fromEmptyStr]
  cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> rfl

theorem decode_response_protobuf_key_sets_error
    (input : Slice Std.U8) (fields : Vec wire.Field)
    (o1 o2 o3 o4 : Option name.Text) (ts : freshness.Timestamp)
    (prof : Std.U64) (hprof : prof = (⟨1, by decide⟩ : Std.U64) ∨
      prof = (⟨2, by decide⟩ : Std.U64))
    (hsize : input.val.length ≤ 4194304)
    (hwire : wire.decode input wire.Frame.Message = .ok (.Ok fields))
    (h1 : context.decode_string fields (⟨1, by decide⟩ : Std.U32) = .ok (.Ok o1))
    (h2 : context.decode_string fields (⟨2, by decide⟩ : Std.U32) = .ok (.Ok o2))
    (h3 : context.decode_string fields (⟨3, by decide⟩ : Std.U32) = .ok (.Ok o3))
    (h4 : context.decode_string fields (⟨4, by decide⟩ : Std.U32) = .ok (.Ok o4))
    (h5 : context.decode_timestamp_field fields = .ok (.Ok ts))
    (h6 : context.decode_varint fields (⟨6, by decide⟩ : Std.U32) = .ok (.Ok (some prof)))
    (rawKs : Vec (Vec Std.U8))
    (h7 : context.decode_bytes fields (⟨7, by decide⟩ : Std.U32) = .ok (.Ok rawKs))
    (keySets : Vec context.KeySet)
    (h8 : context.decode_key_sets_list rawKs = .ok (.Ok keySets))
    (err : context.ContextError)
    (h9 : context.validate_response_key_sets keySets = .ok (.Err err)) :
    context.decode_response_protobuf input = .ok (.Err err) := by
  unfold context.decode_response_protobuf
  have hnot : ¬ (Slice.len input > (⟨4194304, by decide⟩ : Std.Usize)) := by
    show ¬ (4194304 < input.val.length)
    omega
  rcases hprof with rfl | rfl
  · simp only [hnot, ite_false, hwire, bind_ok, alloc.vec.Vec.deref_eq,
      h1, h2, h3, h4, h5, h6,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, fromEmptyStr, h7, h8, h9]
    cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> rfl
  · simp only [hnot, ite_false, hwire, bind_ok, alloc.vec.Vec.deref_eq,
      h1, h2, h3, h4, h5, h6,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, fromEmptyStr, h7, h8, h9]
    cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> rfl

theorem decode_response_protobuf_key_sets_decode_error
    (input : Slice Std.U8) (fields : Vec wire.Field)
    (o1 o2 o3 o4 : Option name.Text) (ts : freshness.Timestamp)
    (prof : Std.U64) (hprof : prof = (⟨1, by decide⟩ : Std.U64) ∨
      prof = (⟨2, by decide⟩ : Std.U64))
    (hsize : input.val.length ≤ 4194304)
    (hwire : wire.decode input wire.Frame.Message = .ok (.Ok fields))
    (h1 : context.decode_string fields (⟨1, by decide⟩ : Std.U32) = .ok (.Ok o1))
    (h2 : context.decode_string fields (⟨2, by decide⟩ : Std.U32) = .ok (.Ok o2))
    (h3 : context.decode_string fields (⟨3, by decide⟩ : Std.U32) = .ok (.Ok o3))
    (h4 : context.decode_string fields (⟨4, by decide⟩ : Std.U32) = .ok (.Ok o4))
    (h5 : context.decode_timestamp_field fields = .ok (.Ok ts))
    (h6 : context.decode_varint fields (⟨6, by decide⟩ : Std.U32) = .ok (.Ok (some prof)))
    (rawKs : Vec (Vec Std.U8))
    (h7 : context.decode_bytes fields (⟨7, by decide⟩ : Std.U32) = .ok (.Ok rawKs))
    (err : context.ContextError)
    (h8 : context.decode_key_sets_list rawKs = .ok (.Err err)) :
    context.decode_response_protobuf input = .ok (.Err err) := by
  unfold context.decode_response_protobuf
  have hnot : ¬ (Slice.len input > (⟨4194304, by decide⟩ : Std.Usize)) := by
    show ¬ (4194304 < input.val.length); omega
  rcases hprof with rfl | rfl
  · simp only [hnot, ite_false, hwire, bind_ok, alloc.vec.Vec.deref_eq,
      h1, h2, h3, h4, h5, h6,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, fromEmptyStr, h7, h8]
    cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> rfl
  · simp only [hnot, ite_false, hwire, bind_ok, alloc.vec.Vec.deref_eq,
      h1, h2, h3, h4, h5, h6,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, fromEmptyStr, h7, h8]
    cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> rfl

theorem decode_response_protobuf_contexts_decode_error
    (input : Slice Std.U8) (fields : Vec wire.Field)
    (o1 o2 o3 o4 : Option name.Text) (ts : freshness.Timestamp)
    (prof : Std.U64) (hprof : prof = (⟨1, by decide⟩ : Std.U64) ∨
      prof = (⟨2, by decide⟩ : Std.U64))
    (hsize : input.val.length ≤ 4194304)
    (hwire : wire.decode input wire.Frame.Message = .ok (.Ok fields))
    (h1 : context.decode_string fields (⟨1, by decide⟩ : Std.U32) = .ok (.Ok o1))
    (h2 : context.decode_string fields (⟨2, by decide⟩ : Std.U32) = .ok (.Ok o2))
    (h3 : context.decode_string fields (⟨3, by decide⟩ : Std.U32) = .ok (.Ok o3))
    (h4 : context.decode_string fields (⟨4, by decide⟩ : Std.U32) = .ok (.Ok o4))
    (h5 : context.decode_timestamp_field fields = .ok (.Ok ts))
    (h6 : context.decode_varint fields (⟨6, by decide⟩ : Std.U32) = .ok (.Ok (some prof)))
    (rawKs : Vec (Vec Std.U8))
    (h7 : context.decode_bytes fields (⟨7, by decide⟩ : Std.U32) = .ok (.Ok rawKs))
    (keySets : Vec context.KeySet)
    (h8 : context.decode_key_sets_list rawKs = .ok (.Ok keySets))
    (h9 : context.validate_response_key_sets keySets = .ok (.Ok ()))
    (rawCtx : Vec (Vec Std.U8))
    (h10 : context.decode_bytes fields (⟨8, by decide⟩ : Std.U32) = .ok (.Ok rawCtx))
    (err : context.ContextError)
    (h11 : context.decode_contexts_list rawCtx = .ok (.Err err)) :
    context.decode_response_protobuf input = .ok (.Err err) := by
  unfold context.decode_response_protobuf
  have hnot : ¬ (Slice.len input > (⟨4194304, by decide⟩ : Std.Usize)) := by
    show ¬ (4194304 < input.val.length); omega
  rcases hprof with rfl | rfl
  · simp only [hnot, ite_false, hwire, bind_ok, alloc.vec.Vec.deref_eq,
      h1, h2, h3, h4, h5, h6,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, fromEmptyStr, h7, h8, h9, h10, h11]
    cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> rfl
  · simp only [hnot, ite_false, hwire, bind_ok, alloc.vec.Vec.deref_eq,
      h1, h2, h3, h4, h5, h6,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, fromEmptyStr, h7, h8, h9, h10, h11]
    cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> rfl

theorem decode_response_protobuf_contexts_validation_error
    (input : Slice Std.U8) (fields : Vec wire.Field)
    (o1 o2 o3 o4 : Option name.Text) (ts : freshness.Timestamp)
    (prof : Std.U64) (hprof : prof = (⟨1, by decide⟩ : Std.U64) ∨
      prof = (⟨2, by decide⟩ : Std.U64))
    (hsize : input.val.length ≤ 4194304)
    (hwire : wire.decode input wire.Frame.Message = .ok (.Ok fields))
    (h1 : context.decode_string fields (⟨1, by decide⟩ : Std.U32) = .ok (.Ok o1))
    (h2 : context.decode_string fields (⟨2, by decide⟩ : Std.U32) = .ok (.Ok o2))
    (h3 : context.decode_string fields (⟨3, by decide⟩ : Std.U32) = .ok (.Ok o3))
    (h4 : context.decode_string fields (⟨4, by decide⟩ : Std.U32) = .ok (.Ok o4))
    (h5 : context.decode_timestamp_field fields = .ok (.Ok ts))
    (h6 : context.decode_varint fields (⟨6, by decide⟩ : Std.U32) = .ok (.Ok (some prof)))
    (rawKs : Vec (Vec Std.U8))
    (h7 : context.decode_bytes fields (⟨7, by decide⟩ : Std.U32) = .ok (.Ok rawKs))
    (keySets : Vec context.KeySet)
    (h8 : context.decode_key_sets_list rawKs = .ok (.Ok keySets))
    (h9 : context.validate_response_key_sets keySets = .ok (.Ok ()))
    (rawCtx : Vec (Vec Std.U8))
    (h10 : context.decode_bytes fields (⟨8, by decide⟩ : Std.U32) = .ok (.Ok rawCtx))
    (contexts : Vec context.Context)
    (h11 : context.decode_contexts_list rawCtx = .ok (.Ok contexts))
    (err : context.ContextError)
    (h12 : context.validate_response_contexts contexts = .ok (.Err err)) :
    context.decode_response_protobuf input = .ok (.Err err) := by
  unfold context.decode_response_protobuf
  have hnot : ¬ (Slice.len input > (⟨4194304, by decide⟩ : Std.Usize)) := by
    show ¬ (4194304 < input.val.length); omega
  rcases hprof with rfl | rfl
  · simp only [hnot, ite_false, hwire, bind_ok, alloc.vec.Vec.deref_eq,
      h1, h2, h3, h4, h5, h6,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, fromEmptyStr, h7, h8, h9, h10, h11, h12]
    cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> rfl
  · simp only [hnot, ite_false, hwire, bind_ok, alloc.vec.Vec.deref_eq,
      h1, h2, h3, h4, h5, h6,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, fromEmptyStr, h7, h8, h9, h10, h11, h12]
    cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> rfl

theorem decode_response_protobuf_valid_grant
    (input : Slice Std.U8) (fields : Vec wire.Field)
    (o1 o2 o3 o4 : Option name.Text) (ts : freshness.Timestamp)
    (hsize : input.val.length ≤ 4194304)
    (hwire : wire.decode input wire.Frame.Message = .ok (.Ok fields))
    (h1 : context.decode_string fields (⟨1, by decide⟩ : Std.U32) = .ok (.Ok o1))
    (h2 : context.decode_string fields (⟨2, by decide⟩ : Std.U32) = .ok (.Ok o2))
    (h3 : context.decode_string fields (⟨3, by decide⟩ : Std.U32) = .ok (.Ok o3))
    (h4 : context.decode_string fields (⟨4, by decide⟩ : Std.U32) = .ok (.Ok o4))
    (h5 : context.decode_timestamp_field fields = .ok (.Ok ts))
    (h6 : context.decode_varint fields (⟨6, by decide⟩ : Std.U32) =
      .ok (.Ok (some (⟨1, by decide⟩ : Std.U64))))
    (rawKs : Vec (Vec Std.U8))
    (h7 : context.decode_bytes fields (⟨7, by decide⟩ : Std.U32) = .ok (.Ok rawKs))
    (keySets : Vec context.KeySet)
    (h8 : context.decode_key_sets_list rawKs = .ok (.Ok keySets))
    (h9 : context.validate_response_key_sets keySets = .ok (.Ok ()))
    (rawCtx : Vec (Vec Std.U8))
    (h10 : context.decode_bytes fields (⟨8, by decide⟩ : Std.U32) = .ok (.Ok rawCtx))
    (contexts : Vec context.Context)
    (h11 : context.decode_contexts_list rawCtx = .ok (.Ok contexts))
    (h12 : context.validate_response_contexts contexts = .ok (.Ok ())) :
    ∃ response : context.Response,
      context.decode_response_protobuf input = .ok (.Ok response) ∧
      response.profile = context.Profile.GrantShaped ∧
      response.key_sets = keySets ∧
      response.contexts = contexts ∧
      response.stamp.expires = ts := by
  unfold context.decode_response_protobuf
  have hnot : ¬ (Slice.len input > (⟨4194304, by decide⟩ : Std.Usize)) := by
    show ¬ (4194304 < input.val.length); omega
  simp only [hnot, ite_false, hwire, bind_ok, alloc.vec.Vec.deref_eq,
    h1, h2, h3, h4, h5, h6,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, fromEmptyStr, h7, h8, h9, h10, h11, h12]
  cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;>
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
theorem decode_response_protobuf_valid_scoped
    (input : Slice Std.U8) (fields : Vec wire.Field)
    (o1 o2 o3 o4 : Option name.Text) (ts : freshness.Timestamp)
    (hsize : input.val.length ≤ 4194304)
    (hwire : wire.decode input wire.Frame.Message = .ok (.Ok fields))
    (h1 : context.decode_string fields (⟨1, by decide⟩ : Std.U32) = .ok (.Ok o1))
    (h2 : context.decode_string fields (⟨2, by decide⟩ : Std.U32) = .ok (.Ok o2))
    (h3 : context.decode_string fields (⟨3, by decide⟩ : Std.U32) = .ok (.Ok o3))
    (h4 : context.decode_string fields (⟨4, by decide⟩ : Std.U32) = .ok (.Ok o4))
    (h5 : context.decode_timestamp_field fields = .ok (.Ok ts))
    (h6 : context.decode_varint fields (⟨6, by decide⟩ : Std.U32) =
      .ok (.Ok (some (⟨2, by decide⟩ : Std.U64))))
    (rawKs : Vec (Vec Std.U8))
    (h7 : context.decode_bytes fields (⟨7, by decide⟩ : Std.U32) = .ok (.Ok rawKs))
    (keySets : Vec context.KeySet)
    (h8 : context.decode_key_sets_list rawKs = .ok (.Ok keySets))
    (h9 : context.validate_response_key_sets keySets = .ok (.Ok ()))
    (rawCtx : Vec (Vec Std.U8))
    (h10 : context.decode_bytes fields (⟨8, by decide⟩ : Std.U32) = .ok (.Ok rawCtx))
    (contexts : Vec context.Context)
    (h11 : context.decode_contexts_list rawCtx = .ok (.Ok contexts))
    (h12 : context.validate_response_contexts contexts = .ok (.Ok ())) :
    ∃ response : context.Response,
      context.decode_response_protobuf input = .ok (.Ok response) ∧
      response.profile = context.Profile.ScopedClaims ∧
      response.key_sets = keySets ∧
      response.contexts = contexts ∧
      response.stamp.expires = ts := by
  unfold context.decode_response_protobuf
  have hnot : ¬ (Slice.len input > (⟨4194304, by decide⟩ : Std.Usize)) := by
    show ¬ (4194304 < input.val.length); omega
  simp only [hnot, ite_false, hwire, bind_ok, alloc.vec.Vec.deref_eq,
    h1, h2, h3, h4, h5, h6,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, fromEmptyStr, h7, h8, h9, h10, h11, h12]
  cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;>
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem ProjectRel.groups_safe
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (profile : context.Profile) (budget : Option Std.Usize)
    (hprof : profile = context.Profile.GrantShaped) :
    ∀ (rest : List (name.Name × Vec name.Name))
      (acc : Vec context.Context) (ks : Vec context.KeySet)
      (out : Vec context.Context) (ksOut : Vec context.KeySet),
      ProjectRel catalog rules profile budget rest acc ks (.ok (out, ksOut)) →
      (∀ c ∈ acc.val, GroupsSafe c.claims) →
      ∀ c ∈ out.val, GroupsSafe c.claims := by
  intro rest
  induction rest with
  | nil =>
    intro acc ks out ksOut hrel hacc
    cases hrel
    exact hacc
  | cons p tail ih =>
    rcases p with ⟨anchor, requested⟩
    intro acc ks out ksOut hrel hacc
    cases hrel with
    | cons_ok hstep hpush hrec =>
      have hctx : GroupsSafe _ :=
        (project_context_output_invariants catalog rules anchor requested profile budget
          ks _ _ hprof hstep).2.2
      rename_i ctx ks1 acc1
      have hacc1 : ∀ c ∈ acc1.val, GroupsSafe c.claims := by
        rw [alloc.vec.Vec.push_eq_ok_iff] at hpush
        intro c hc
        rw [hpush] at hc
        rcases List.mem_append.mp hc with hmem | hsingle
        · exact hacc c hmem
        · simp only [List.mem_singleton] at hsingle
          subst hsingle
          exact hctx
      exact ih acc1 ks1 out ksOut hrec hacc1

theorem project_loop_grant_safe
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (profile : context.Profile) (budget : Option Std.Usize)
    (hprof : profile = context.Profile.GrantShaped)
    (rest : List (name.Name × Vec name.Name))
    (acc out : Vec context.Context) (ks ksOut : Vec context.KeySet)
    (hroom : acc.val.length + rest.length < UScalarTy.Usize.size)
    (hloop : context.project_loop ⟨rest⟩ catalog rules profile budget acc ks =
      .ok (out, ksOut))
    (hacc : ∀ c ∈ acc.val, GroupsSafe c.claims) :
    ∀ c ∈ out.val, GroupsSafe c.claims := by
  obtain ⟨out', hrel, hloop'⟩ :=
    project_loop_total catalog rules profile budget rest acc ks hroom
  have heq : out' = .ok (out, ksOut) := by rw [← hloop', hloop]
  rw [heq] at hrel
  exact ProjectRel.groups_safe catalog rules profile budget hprof rest acc ks out ksOut hrel hacc

theorem project_direct_grant_safe
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (_query : context.Query) (_snapshot : context.Snapshot)
    (_etag _subject : name.Text) (_aliases : Slice alias.Alias)
    (_errors : policy.ErrorPolicy)
    (resolved : Vec (name.Name × Vec name.Name))
    (contexts : Vec context.Context) (keySets : Vec context.KeySet)
    (hloop : context.project_loop
      (⟨resolved.val⟩ : core.slice.iter.Iter (name.Name × Vec name.Name))
      catalog rules context.Profile.GrantShaped none
      (alloc.vec.Vec.new context.Context) (alloc.vec.Vec.new context.KeySet) =
      .ok (contexts, keySets)) :
    ∀ c ∈ contexts.val, GroupsSafe c.claims := by
  apply project_loop_grant_safe catalog rules context.Profile.GrantShaped none rfl
    resolved.val (alloc.vec.Vec.new context.Context) contexts
    (alloc.vec.Vec.new context.KeySet) keySets
  · simpa using resolved.bound
  · exact hloop
  · intro c hc
    simp at hc

theorem query_permission_contexts_etag_fail
    (srv : server.Server) (caller : server.Caller) (query : context.Query)
    (snapshot : context.Snapshot) (aliases : Slice alias.Alias)
    (rules : Vec policy.Rule) (e : Error)
    (hgrants : policy.expand.effective_grants srv.catalog srv.policy caller srv.projection =
      .ok (.Ok rules))
    (hetag : descriptor.Catalog.etag srv.catalog = .fail e) :
    server.Server.query_permission_contexts srv caller query snapshot aliases = .fail e := by
  simp [server.Server.query_permission_contexts, hgrants, hetag, bind_ok]

theorem query_permission_contexts_etag_exhausted
    (srv : server.Server) (caller : server.Caller) (query : context.Query)
    (snapshot : context.Snapshot) (aliases : Slice alias.Alias)
    (rules : Vec policy.Rule)
    (hgrants : policy.expand.effective_grants srv.catalog srv.policy caller srv.projection =
      .ok (.Ok rules))
    (hetag : descriptor.Catalog.etag srv.catalog = .exhausted) :
    server.Server.query_permission_contexts srv caller query snapshot aliases = .exhausted := by
  simp [server.Server.query_permission_contexts, hgrants, hetag, bind_ok]

theorem decode_response_protobuf_first_string_error
    (input : Slice Std.U8) (fields : Vec wire.Field)
    (err : context.ContextError)
    (hsize : input.val.length ≤ 4194304)
    (hwire : wire.decode input wire.Frame.Message = .ok (.Ok fields))
    (h1 : context.decode_string fields (⟨1, by decide⟩ : Std.U32) = .ok (.Err err)) :
    context.decode_response_protobuf input = .ok (.Err err) := by
  unfold context.decode_response_protobuf
  have hnot : ¬ (Slice.len input > (⟨4194304, by decide⟩ : Std.Usize)) := by
    show ¬ (4194304 < input.val.length); omega
  simp only [hnot, ite_false, hwire, bind_ok, alloc.vec.Vec.deref_eq,
    h1, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]
  rfl

theorem decode_response_protobuf_unknown_profile_three
    (input : Slice Std.U8) (fields : Vec wire.Field)
    (o1 o2 o3 o4 : Option name.Text) (ts : freshness.Timestamp)
    (hsize : input.val.length ≤ 4194304)
    (hwire : wire.decode input wire.Frame.Message = .ok (.Ok fields))
    (h1 : context.decode_string fields (⟨1, by decide⟩ : Std.U32) = .ok (.Ok o1))
    (h2 : context.decode_string fields (⟨2, by decide⟩ : Std.U32) = .ok (.Ok o2))
    (h3 : context.decode_string fields (⟨3, by decide⟩ : Std.U32) = .ok (.Ok o3))
    (h4 : context.decode_string fields (⟨4, by decide⟩ : Std.U32) = .ok (.Ok o4))
    (h5 : context.decode_timestamp_field fields = .ok (.Ok ts))
    (h6 : context.decode_varint fields (⟨6, by decide⟩ : Std.U32) =
      .ok (.Ok (some (⟨3, by decide⟩ : Std.U64)))) :
    context.decode_response_protobuf input =
      .ok (.Err context.ContextError.UnknownProfile) := by
  unfold context.decode_response_protobuf
  have hnot : ¬ (Slice.len input > (⟨4194304, by decide⟩ : Std.Usize)) := by
    show ¬ (4194304 < input.val.length); omega
  simp only [hnot, ite_false, hwire, bind_ok, alloc.vec.Vec.deref_eq,
    h1, h2, h3, h4, h5, h6, core.result.Result.Insts.CoreOpsTry.branch,
    fromEmptyStr]
  cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> rfl

theorem ProjectRel.unique
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (profile : context.Profile) (budget : Option Std.Usize)
    (rest : List (name.Name × Vec name.Name))
    (acc : Vec context.Context) (ks : Vec context.KeySet)
    (res₁ res₂ : Result (Vec context.Context × Vec context.KeySet))
    (h₁ : ProjectRel catalog rules profile budget rest acc ks res₁)
    (h₂ : ProjectRel catalog rules profile budget rest acc ks res₂) :
    res₁ = res₂ := by
  rw [← project_loop_eq_of_rel catalog rules profile budget rest acc ks res₁ h₁,
    ← project_loop_eq_of_rel catalog rules profile budget rest acc ks res₂ h₂]

theorem project_direct_response_grant_safe
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (query : context.Query) (snapshot : context.Snapshot)
    (etag subject : name.Text) (aliases : Slice alias.Alias)
    (errors : policy.ErrorPolicy)
    (service token : name.Text) (exp : freshness.Timestamp)
    (resolved : Vec (name.Name × Vec name.Name))
    (contexts : Vec context.Context) (keySets : Vec context.KeySet)
    (h : catalog.service = some service)
    (hsame : query.service = service) (hnonempty : query.anchors.val ≠ [])
    (hnotbig : ¬ 1024 < query.anchors.val.length)
    (hval : context.validate_query_anchors catalog
      (alloc.vec.Vec.deref query.anchors) aliases = .ok (.Ok ()))
    (hfence : freshness.Source.fence snapshot.source query.floor = .ok (.Ok token))
    (hexp : freshness.Timestamp.earlier snapshot.proof_expiry snapshot.session_expiry =
      .ok exp)
    (hresolve : context.resolve_anchors catalog
      (alloc.vec.Vec.deref query.anchors) aliases = .ok (.Ok resolved))
    (hloop : context.project_loop
      (⟨resolved.val⟩ : core.slice.iter.Iter (name.Name × Vec name.Name))
      catalog rules context.Profile.GrantShaped none
      (alloc.vec.Vec.new context.Context) (alloc.vec.Vec.new context.KeySet) =
      .ok (contexts, keySets)) :
    ∃ response : context.Response,
      context.project catalog rules query snapshot etag subject aliases
        context.Projection.Direct errors = .ok (.Ok response) ∧
      response.profile = context.Profile.GrantShaped ∧
      response.key_sets = keySets ∧
      response.contexts = contexts ∧
      ∀ c ∈ response.contexts.val, GroupsSafe c.claims := by
  have hdispatch := project_direct_dispatch catalog rules query snapshot etag subject
    aliases errors service token exp resolved contexts keySets h hsame hnonempty
    hnotbig hval hfence hexp hresolve hloop
  let response : context.Response :=
    { stamp :=
        { service := service, descriptor_etag := etag, subject := subject,
          token := token, expires := exp },
      profile := context.Profile.GrantShaped,
      key_sets := keySets, contexts := contexts }
  refine ⟨response, hdispatch, rfl, rfl, rfl, ?_⟩
  exact project_direct_grant_safe catalog rules query snapshot etag subject aliases
    errors resolved contexts keySets hloop

end AuthzProof.ContextProjectComplete
