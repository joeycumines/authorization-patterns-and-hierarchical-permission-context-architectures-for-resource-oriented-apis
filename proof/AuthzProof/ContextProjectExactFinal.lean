module
public import AuthzProof.ContextProjectFull
public import AuthzProof.FreshnessComplete

/-! Final universal exactness and totality laws for permission-context
    projection: resolved-anchor synthesis, per-context projection, full
    `context.project`, and the server query entry point.  Every theorem below
    characterizes the unedited generated definitions. -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
open alloc.vec (Vec)
namespace AuthzProof.ContextProjectExactFinal
open AuthzProof
open AuthzProof.ContextExtraLaws
open AuthzProof.ContextProjectComplete

-- ------------------------------------------------------------------
-- Small local loop and collection helpers

private theorem loop_done_of_body {σ α : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ α)) (x : σ) (y : α)
    (h : body x = .ok (.done y)) (hpos : 0 < LoopBound.steps x) :
    loop body x = .ok y := by
  have hpos' : LoopBound.steps x = (LoopBound.steps x - 1) + 1 := by omega
  unfold loop
  rw [hpos']
  simp [iterate, h]

private theorem loop_fail_of_body {σ α : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ α)) (x : σ) (e : Error)
    (h : body x = .fail e) (hpos : 0 < LoopBound.steps x) :
    loop body x = .fail e := by
  have hpos' : LoopBound.steps x = (LoopBound.steps x - 1) + 1 := by omega
  unfold loop
  rw [hpos']
  simp [iterate, h]

private theorem loop_exhausted_of_body {σ α : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ α)) (x : σ)
    (h : body x = .exhausted) (hpos : 0 < LoopBound.steps x) :
    loop body x = .exhausted := by
  have hpos' : LoopBound.steps x = (LoopBound.steps x - 1) + 1 := by omega
  unfold loop
  rw [hpos']
  simp [iterate, h]

private theorem loop_cont_of_body {σ α : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ α)) (x x' : σ)
    (h : body x = .ok (.cont x'))
    (hsteps : LoopBound.steps x = LoopBound.steps x' + 1) :
    loop body x = loop body x' := by
  unfold loop
  rw [hsteps]
  simp [iterate, h]

private theorem usize_add_one_ok_local (i : Std.Usize)
    (h : i.val + 1 < UScalarTy.Usize.size) :
    i + (⟨1, by decide⟩ : Std.Usize) = Result.ok (⟨i.val + 1, h⟩ : Std.Usize) :=
  UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) h

private theorem usize_index_pos_of_drop {α : Type} {s : Slice α} {i : Std.Usize}
    {x : α} {rest : List α} (hdrop : s.val.drop i.val = x :: rest) :
    i.val < s.val.length := by
  have hlen := congrArg List.length hdrop
  simp at hlen
  omega

private theorem slice_index_of_drop {α : Type} {s : Slice α} {i : Std.Usize}
    {x : α} {rest : List α} (hdrop : s.val.drop i.val = x :: rest) :
    Slice.index_usize s i = .ok x := by
  have hlt := usize_index_pos_of_drop hdrop
  apply Slice.index_usize_eq_ok_iff.mpr
  refine ⟨hlt, ?_⟩
  have h := hdrop
  rw [List.drop_eq_getElem_cons hlt] at h
  exact (List.cons.injEq _ _ _ _).mp h |>.1

private theorem drop_tail_of_drop {α : Type} {s : Slice α} {i : Std.Usize}
    {x : α} {rest : List α} (hdrop : s.val.drop i.val = x :: rest) :
    s.val.drop (i.val + 1) = rest := by
  have hlt := usize_index_pos_of_drop hdrop
  have h := hdrop
  rw [List.drop_eq_getElem_cons hlt] at h
  exact (List.cons.injEq _ _ _ _).mp h |>.2

-- ------------------------------------------------------------------
-- Capacity-level totality and exact specification of sorted insertion

private theorem name_order_cases
    (horder : ∀ a b : name.Name, ∃ o, context.name_order a b = .ok o)
    (a b : name.Name) : ∃ o, context.name_order a b = .ok o := horder a b

private theorem insertNameSemAux_total
    (cmp : name.Name → name.Name → Result Ordering)
    (hcmp : ∀ a b : name.Name, ∃ o, cmp a b = .ok o)
    (orig : List name.Name) (value : name.Name)
    (hroom : orig.length + 2 < UScalarTy.Usize.size) :
    ∀ (rest : List name.Name) (out : List name.Name) (inserted : Bool),
      out.length + rest.length = orig.length + (if inserted then 1 else 0) →
      ∃ xs, insertNameSemAux cmp orig value out inserted rest = .ok xs := by
  intro rest
  induction rest with
  | nil =>
    intro out inserted hinv
    have hfits : out.length + 1 < UScalarTy.Usize.size := by
      cases inserted <;> simp_all <;> omega
    cases inserted with
    | true =>
      refine ⟨out, ?_⟩
      simp only [insertNameSemAux, ite_true]
    | false =>
      refine ⟨out ++ [value], ?_⟩
      simp only [insertNameSemAux, Bool.false_eq_true, ite_false, hfits, ite_true]
  | cons x tail ih =>
    intro out inserted hinv
    obtain ⟨o, ho⟩ := hcmp x value
    have hlt1 : out.length + 1 < UScalarTy.Usize.size := by
      cases inserted <;> simp_all <;> omega
    have hlt2 : out.length + 2 < UScalarTy.Usize.size := by
      cases inserted <;> simp_all <;> omega
    unfold insertNameSemAux
    rw [ho]
    cases o with
    | eq => exact ⟨orig, rfl⟩
    | lt =>
      simp only [hlt1, ite_true]
      have hinv' : (out ++ [x]).length + tail.length =
          orig.length + (if inserted then 1 else 0) := by
        simp only [List.length_append, List.length_singleton]
        cases inserted <;> simp_all <;> omega
      exact ih (out ++ [x]) inserted hinv'
    | gt =>
      cases inserted with
      | true =>
        simp only [hlt1, ite_true]
        have hinvT : out.length + (tail.length + 1) = orig.length + 1 := by
          simpa only [List.length_cons] using hinv
        have hinv' : (out ++ [x]).length + tail.length = orig.length + 1 := by
          simp only [List.length_append, List.length_singleton]
          omega
        simpa using ih (out ++ [x]) true hinv'
      | false =>
        simp only [Bool.false_eq_true, ite_false, hlt2, ite_true]
        have hinvF : out.length + (tail.length + 1) = orig.length := by
          simpa only [List.length_cons] using hinv
        have hinv' : (out ++ [value] ++ [x]).length + tail.length = orig.length + 1 := by
          simp only [List.length_append, List.length_singleton]
          omega
        simpa using ih (out ++ [value] ++ [x]) true hinv'

private theorem insertNameSpec_ok_of_room
    (list : Vec name.Name) (value : name.Name)
    (horder : ∀ a b : name.Name, ∃ o, context.name_order a b = .ok o)
    (hroom : list.val.length + 3 < UScalarTy.Usize.size) :
    ∃ xs, insertNameSpec context.name_order list.val value = .ok xs := by
  unfold insertNameSpec
  exact insertNameSemAux_total context.name_order horder list.val value
    (by omega) list.val [] false (by simp)

theorem insert_sorted_name_total
    (list : Vec name.Name) (value : name.Name)
    (horder : ∀ a b : name.Name, ∃ o, context.name_order a b = .ok o)
    (hroom : list.val.length + 3 < UScalarTy.Usize.size) :
    ∃ v, context.insert_sorted_name list value = .ok v ∧
      ∃ xs, insertNameSpec context.name_order list.val value = .ok xs ∧
        v.val = xs := by
  obtain ⟨xs, hxs⟩ := insertNameSpec_ok_of_room list value horder hroom
  have hbound := insertNameSpec_bound list value xs hxs
  let v : Vec name.Name := ⟨xs, hbound⟩
  refine ⟨v, ?_, xs, hxs, rfl⟩
  exact (insert_sorted_name_ok_iff list value v).mpr ⟨xs, hxs, rfl⟩

-- ------------------------------------------------------------------
-- Exact first-match search loops used by `resolve_anchors`

private def findCanonicalAux (base : Nat)
    (l : List (name.Name × Vec name.Name)) (canonical : name.Name) : Option Nat :=
  match l with
  | [] => none
  | p :: rest =>
      if NameEqB p.1 canonical then some base
      else findCanonicalAux (base + 1) rest canonical

private def OptNatMatches (opt : Option Std.Usize) (nat : Option Nat) : Prop :=
  match opt, nat with
  | none, none => True
  | some u, some n => u.val = n
  | _, _ => False

private def findBody (out : Vec (name.Name × Vec name.Name))
    (canonical : name.Name) (idx : Std.Usize) :
    Result (ControlFlow Std.Usize (Option Std.Usize)) := do
  let i := alloc.vec.Vec.len out
  if idx < i then
    let (n, _) ← alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice (name.Name × Vec name.Name)) out idx
    let b ← name.Name.Insts.CoreCmpPartialEqName.eq n canonical
    if b then Result.ok (ControlFlow.done (some idx))
    else
      let idx1 ← idx + (⟨1, by decide⟩ : Std.Usize)
      Result.ok (ControlFlow.cont idx1)
  else Result.ok (ControlFlow.done none)

private theorem find_body_eq0 (out : Vec (name.Name × Vec name.Name))
    (canonical : name.Name) (idx : Std.Usize) :
    context.resolve_anchors_loop0_loop0.body out canonical idx =
      findBody out canonical idx := rfl

private theorem find_body_eq1 (out : Vec (name.Name × Vec name.Name))
    (canonical : name.Name) (idx : Std.Usize) :
    context.resolve_anchors_loop0_loop1.body out canonical idx =
      findBody out canonical idx := rfl

private theorem find_body_eq2 (out : Vec (name.Name × Vec name.Name))
    (canonical : name.Name) (idx : Std.Usize) :
    context.resolve_anchors_loop0_loop2.body out canonical idx =
      findBody out canonical idx := rfl

private theorem find_body_eq3 (out : Vec (name.Name × Vec name.Name))
    (canonical : name.Name) (idx : Std.Usize) :
    context.resolve_anchors_loop0_loop3.body out canonical idx =
      findBody out canonical idx := rfl

private theorem findCanonicalAux_none_iff (base : Nat)
    (l : List (name.Name × Vec name.Name)) (canonical : name.Name) :
    findCanonicalAux base l canonical = none ↔ ∀ p ∈ l, p.1 ≠ canonical := by
  induction l generalizing base with
  | nil => simp [findCanonicalAux]
  | cons p rest ih =>
    by_cases hb : NameEqB p.1 canonical = true
    · have heq : p.1 = canonical := (nameEqB_true_iff p.1 canonical).mp hb
      constructor
      · intro h
        simp only [findCanonicalAux, hb, ite_true] at h
        cases h
      · intro hall
        exact (hall p List.mem_cons_self heq).elim
    · have hf : NameEqB p.1 canonical = false := by
        cases h' : NameEqB p.1 canonical <;> simp_all
      have hne : p.1 ≠ canonical := fun e => hb ((nameEqB_true_iff p.1 canonical).mpr e)
      simp only [findCanonicalAux, hf, Bool.false_eq_true, ite_false]
      rw [ih]
      simp [hne]

private theorem findCanonicalAux_some (base : Nat)
    (l : List (name.Name × Vec name.Name)) (canonical : name.Name) (j : Nat)
    (h : findCanonicalAux base l canonical = some j) :
    base ≤ j ∧ ∃ hlt : j - base < l.length,
      (l[j - base]'hlt).1 = canonical := by
  induction l generalizing base with
  | nil => simp [findCanonicalAux] at h
  | cons p rest ih =>
    by_cases hb : NameEqB p.1 canonical = true
    · simp only [findCanonicalAux, hb, ite_true, Option.some.injEq] at h
      subst h
      refine ⟨Nat.le_refl _, ⟨by simp, ?_⟩⟩
      have heq := (nameEqB_true_iff p.1 canonical).mp hb
      simpa using heq
    · have hf : NameEqB p.1 canonical = false := by
        cases h' : NameEqB p.1 canonical <;> simp_all
      simp only [findCanonicalAux, hf, Bool.false_eq_true, ite_false] at h
      obtain ⟨hle, hlt, heq⟩ := ih (base + 1) h
      have hsub : j - base = (j - (base + 1)) + 1 := by omega
      have hlt' : j - base < (p :: rest).length := by
        simp only [List.length_cons]
        omega
      have heqget : (p :: rest)[j - base]'hlt' = rest[j - (base + 1)]'hlt := by
        have hsucc := List.getElem_cons_succ (a := p) (l := rest)
          (i := j - (base + 1)) (h := hlt)
        simpa [hsub] using hsucc
      refine ⟨by omega, ⟨hlt', ?_⟩⟩
      rw [heqget]
      exact heq

private theorem findCanonicalAux_none_get (base : Nat)
    (l : List (name.Name × Vec name.Name)) (canonical : name.Name)
    (h : findCanonicalAux base l canonical = none) :
    ∀ k (hk : k < l.length), (l[k]'hk).1 ≠ canonical := by
  intro k hk
  exact (findCanonicalAux_none_iff base l canonical).mp h (l[k]'hk) (List.getElem_mem hk)

private theorem find_runs_generic
    (body : Vec (name.Name × Vec name.Name) → name.Name → Std.Usize →
      Result (ControlFlow Std.Usize (Option Std.Usize)))
    (hbody : ∀ out canonical idx, body out canonical idx = findBody out canonical idx)
    (out : Vec (name.Name × Vec name.Name)) (canonical : name.Name) :
    ∀ (rest : List (name.Name × Vec name.Name)) (i : Std.Usize),
      out.val.drop i.val = rest →
      ∃ (n : Nat) (opt : Option Std.Usize),
        n ≤ rest.length + 1 ∧
        OptNatMatches opt (findCanonicalAux i.val rest canonical) ∧
        Runs (fun k => body out canonical k) i n (.ok opt) := by
  intro rest
  induction rest with
  | nil =>
    intro i hdrop
    have hnot : ¬ i < alloc.vec.Vec.len out := by
      show ¬ i.val < out.val.length
      have hle : out.val.length ≤ i.val := List.drop_eq_nil_iff.mp hdrop
      omega
    have hstep : body out canonical i = .ok (.done none) := by
      rw [hbody]
      simp [findBody, hnot]
    exact ⟨1, none, Nat.le_refl _, by simp [findCanonicalAux, OptNatMatches], .done hstep⟩
  | cons p tail ih =>
    rcases p with ⟨n, v⟩
    intro i hdrop
    have hlt : i.val < out.val.length := usize_index_pos_of_drop hdrop
    have hcond : i < alloc.vec.Vec.len out := hlt
    have hidx : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice (name.Name × Vec name.Name)) out i =
        .ok (n, v) := by
      apply Slice.index_usize_eq_ok_iff.mpr
      refine ⟨hlt, ?_⟩
      have h := hdrop
      rw [List.drop_eq_getElem_cons hlt] at h
      exact (List.cons.injEq _ _ _ _).mp h |>.1
    have htail : out.val.drop (i.val + 1) = tail := drop_tail_of_drop hdrop
    have hroom : i.val + 1 < UScalarTy.Usize.size := by
      have := out.bound; omega
    let j : Std.Usize := ⟨i.val + 1, hroom⟩
    have hjval : j.val = i.val + 1 := rfl
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
      usize_add_one_ok_local i hroom
    have hbeq := name_eq_decide n canonical
    have hfbody : findBody out canonical i =
        (if NameEqB n canonical then Result.ok (ControlFlow.done (some i))
         else Result.ok (ControlFlow.cont j)) := by
      simp only [findBody, hcond, ite_true, bind_ok, hidx, hbeq]
      by_cases hb : NameEqB n canonical = true <;> simp [hb, hnext]
    by_cases hsame : NameEqB n canonical = true
    · have hbodyi : body out canonical i = .ok (.done (some i)) := by
        rw [hbody, hfbody]; simp [hsame]
      refine ⟨1, some i, Nat.succ_le_succ (Nat.zero_le _), ?_, .done hbodyi⟩
      simp [OptNatMatches, findCanonicalAux, hsame]
    · have hfalse : NameEqB n canonical = false := by
        cases h' : NameEqB n canonical <;> simp_all
      have hbodyi : body out canonical i = .ok (.cont j) := by
        rw [hbody, hfbody]; simp [hfalse]
      obtain ⟨m, opt, bound, matchOpt, run⟩ := ih j htail
      refine ⟨m + 1, opt, Nat.succ_le_succ bound, ?_, .cont hbodyi run⟩
      simpa [OptNatMatches, findCanonicalAux, hfalse, j] using matchOpt

private theorem find_loop_generic
    (body : Vec (name.Name × Vec name.Name) → name.Name → Std.Usize →
      Result (ControlFlow Std.Usize (Option Std.Usize)))
    (hbody : ∀ out canonical idx, body out canonical idx = findBody out canonical idx)
    (out : Vec (name.Name × Vec name.Name)) (canonical : name.Name) (idx : Std.Usize) :
    ∃ opt : Option Std.Usize,
      loop (fun k => body out canonical k) idx = .ok opt ∧
      OptNatMatches opt (findCanonicalAux idx.val (out.val.drop idx.val) canonical) := by
  obtain ⟨n, opt, bound, matchOpt, run⟩ := find_runs_generic body hbody out canonical
    (out.val.drop idx.val) idx rfl
  have hsteps : n ≤ LoopBound.steps idx := by
    show n ≤ UScalarTy.Usize.size - idx.val
    have hlen : (out.val.drop idx.val).length = out.val.length - idx.val :=
      List.length_drop
    have hout := out.bound
    have hidx := idx.bound
    by_cases hle : idx.val ≤ out.val.length
    · rw [hlen] at bound
      omega
    · have hnil : out.val.drop idx.val = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [hnil] at bound
      simp at bound
      omega
  exact ⟨opt, run.iterate_eq hsteps, matchOpt⟩

private theorem find_loop0_eq
    (out : Vec (name.Name × Vec name.Name)) (canonical : name.Name) (idx : Std.Usize) :
    ∃ opt : Option Std.Usize,
      context.resolve_anchors_loop0_loop0 out canonical idx = .ok opt ∧
      OptNatMatches opt (findCanonicalAux idx.val (out.val.drop idx.val) canonical) := by
  obtain ⟨opt, h, m⟩ := find_loop_generic
    (fun o c i => context.resolve_anchors_loop0_loop0.body o c i)
    (fun o c i => find_body_eq0 o c i) out canonical idx
  exact ⟨opt, by simpa only [context.resolve_anchors_loop0_loop0] using h, m⟩

private theorem find_loop1_eq
    (out : Vec (name.Name × Vec name.Name)) (canonical : name.Name) (idx : Std.Usize) :
    ∃ opt : Option Std.Usize,
      context.resolve_anchors_loop0_loop1 out canonical idx = .ok opt ∧
      OptNatMatches opt (findCanonicalAux idx.val (out.val.drop idx.val) canonical) := by
  obtain ⟨opt, h, m⟩ := find_loop_generic
    (fun o c i => context.resolve_anchors_loop0_loop1.body o c i)
    (fun o c i => find_body_eq1 o c i) out canonical idx
  exact ⟨opt, by simpa only [context.resolve_anchors_loop0_loop1] using h, m⟩

private theorem find_loop2_eq
    (out : Vec (name.Name × Vec name.Name)) (canonical : name.Name) (idx : Std.Usize) :
    ∃ opt : Option Std.Usize,
      context.resolve_anchors_loop0_loop2 out canonical idx = .ok opt ∧
      OptNatMatches opt (findCanonicalAux idx.val (out.val.drop idx.val) canonical) := by
  obtain ⟨opt, h, m⟩ := find_loop_generic
    (fun o c i => context.resolve_anchors_loop0_loop2.body o c i)
    (fun o c i => find_body_eq2 o c i) out canonical idx
  exact ⟨opt, by simpa only [context.resolve_anchors_loop0_loop2] using h, m⟩

private theorem find_loop3_eq
    (out : Vec (name.Name × Vec name.Name)) (canonical : name.Name) (idx : Std.Usize) :
    ∃ opt : Option Std.Usize,
      context.resolve_anchors_loop0_loop3 out canonical idx = .ok opt ∧
      OptNatMatches opt (findCanonicalAux idx.val (out.val.drop idx.val) canonical) := by
  obtain ⟨opt, h, m⟩ := find_loop_generic
    (fun o c i => context.resolve_anchors_loop0_loop3.body o c i)
    (fun o c i => find_body_eq3 o c i) out canonical idx
  exact ⟨opt, by simpa only [context.resolve_anchors_loop0_loop3] using h, m⟩

end AuthzProof.ContextProjectExactFinal
