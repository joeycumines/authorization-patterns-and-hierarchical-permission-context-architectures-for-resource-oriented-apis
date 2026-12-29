module
public import AuthzProof.AdviceTruth
public import AuthzProof.AliasRanges

/-! §4.4. **What the client offers for a call.** A call is looked up, bound and
    checked just as the server would bind it, and the verdict is computed from the
    client's contexts. A call the client cannot settle is left to the server. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.AdviceOffer
open Advice AdviceTruth ClientTruth ClientExpand Gives Binder Triple Grants
open PlanAddresses (Settled Placed)

/-! ## Walking a slice into a vector -/

theorem index_map {α β : Type} (xs : Slice α) (body : Vec β × Std.Usize → Result (ControlFlow (Vec β × Std.Usize) (Vec β))) (R : α → β → Prop)
    (acc : Vec β) (room : acc.val.length + xs.val.length < UScalarTy.Usize.size)
    (stop : ∀ v i, ¬ i < Slice.len xs → body (v, i) = .ok (.done v))
    (turn : ∀ v (i : Std.Usize) x, i < Slice.len xs → x ∈ xs.val → Slice.index_usize xs i = .ok x →
      ∃ y, R x y ∧ body (v, i) = (alloc.vec.Vec.push v y >>= fun w => (i + (⟨1, by decide⟩ : Std.Usize)) >>= fun j => .ok (.cont (w, j)))) :
    ∃ out, loop body (acc, (⟨0, by decide⟩ : Std.Usize)) = .ok out ∧ ∃ ys, List.Forall₂ R xs.val ys ∧ out.val = acc.val ++ ys := by
  refine total (loop_total (body := body)
    (fun s => s.2.val ≤ xs.val.length ∧ ∃ ys, List.Forall₂ R (xs.val.take s.2.val) ys ∧ s.1.val = acc.val ++ ys)
    (fun s => xs.val.length - s.2.val) (fun out => ∃ ys, List.Forall₂ R xs.val ys ∧ out.val = acc.val ++ ys) ?_ _
    ⟨Nat.zero_le _, [], by simp, by simp⟩ (by change xs.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro ⟨v, i⟩ ⟨le, ys, each, eq⟩
  dsimp only at le each eq
  refine total_iff.mpr fun _ => ?_
  by_cases lt : i.val < xs.val.length
  case neg =>
    refine ⟨_, stop v i (by change ¬ i.val < (Slice.len xs).val; rwa [Slice.len_val]), ys, ?_, eq⟩
    rwa [List.take_of_length_le (by omega)] at each
  obtain ⟨y, r, run⟩ := turn v i xs.val[i.val] (by change i.val < (Slice.len xs).val; rwa [Slice.len_val]) (List.getElem_mem lt) (Slice.index_usize_of_lt xs i lt)
  have size : ys.length = i.val := by rw [← each.length_eq, List.length_take]; omega
  let w : Vec β := ⟨v.val ++ [y], by simp [eq, size]; omega⟩
  let j : Std.Usize := ⟨i.val + 1, by omega⟩
  have push : alloc.vec.Vec.push v y = .ok w := Vec.push_eq_ok_iff.mpr rfl
  have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := UScalar.add_eq_ok_iff.mpr rfl
  refine ⟨.cont (w, j), by rw [run, push, bind_ok, add, bind_ok], ⟨lt, ys ++ [y], ?_, by simp [w, eq]⟩, by change _ - (i.val + 1) < _ - i.val; omega⟩
  change List.Forall₂ R (xs.val.take (i.val + 1)) _
  rw [List.take_add_one, List.getElem?_eq_getElem lt]
  exact each_push each r

theorem same_list {α : Type} {xs ys : List α} (h : List.Forall₂ (fun x y => y = x) xs ys) : ys = xs := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [a, ih]

/-! ## Copying checks -/

theorem check_clone (c : request.Check) : request.Check.Insts.CoreCloneClone.clone c = .ok c := by
  obtain ⟨p, t, rep, sup, ind, missing, a, hidden⟩ := c
  have hp : descriptor.Permission.Insts.CoreCloneClone.clone p = .ok p := by cases p with | mk k r o a e => cases a <;> rfl
  have ht : descriptor.Target.Insts.CoreCloneClone.clone t = .ok t := by cases t <;> rfl
  have ha (a : request.Address) : request.Address.Insts.CoreCloneClone.clone a = .ok a := by
    cases a with
    | Missing ps =>
      have : alloc.vec.CloneVec.clone domain.Pattern.Insts.CoreCloneClone ps = .ok ps :=
        alloc.vec.CloneVec.clone_eq_self_iff.mpr fun q _ => Alternation.pattern_same q
      simp only [request.Address.Insts.CoreCloneClone.clone, this, bind_ok]
    | Concrete n => simp only [request.Address.Insts.CoreCloneClone.clone, nameClone, bind_ok]
    | Wildcard q => simp only [request.Address.Insts.CoreCloneClone.clone, Alternation.pattern_same, bind_ok]
    | _ => rfl
  simp only [request.Check.Insts.CoreCloneClone.clone, hp, ht, ha, textClone, bind_ok]
  cases hidden with
  | none => rfl
  | some absent => simp only [lift, core.clone.impls.CloneBool.clone, core.option.Option.clone, ha, bind_ok, pure]

theorem push_checks (out : Vec request.Check) (cs : Slice request.Check) (room : out.val.length + cs.val.length < UScalarTy.Usize.size) :
    ∃ r, client.push_checks out cs (⟨0, by decide⟩ : Std.Usize) = .ok r ∧ r.val = out.val ++ cs.val := by
  obtain ⟨r, run, ys, each, eq⟩ := index_map cs (fun s => client.push_checks_loop.body cs s.1 s.2) (fun x y => y = x) out room
    (fun v i h => by simp only [client.push_checks_loop.body, h, ↓reduceIte])
    (fun v i c h _ at_ => ⟨c, rfl, by simp only [client.push_checks_loop.body, h, ↓reduceIte, at_, bind_ok, check_clone]⟩)
  exact ⟨r, run, by rw [eq, same_list each]⟩

/-! ## One item, and the whole call -/

def Unnamed (it : request.Item) : Prop := it.address = some .Unbound

theorem is_unnamed (it : request.Item) : Tests (request.Item.is_unnamed it) (Unnamed it) := by
  unfold request.Item.is_unnamed Unnamed
  cases it.address with
  | none => exact ⟨false, rfl, by simp⟩
  | some a => cases a <;> first | exact ⟨true, rfl, by simp⟩ | exact ⟨false, rfl, by simp⟩

/-- Some check asks for a permission outside the caller's ceiling. -/
def Beyond (ceiling : policy.Ceiling) (cs : List request.Check) : Prop := ∃ c ∈ cs, ¬ Selectors.Permits ceiling c.permission

/-- One item of a batch whose items succeed or fail apart: the call's own checks with the item's. -/
def Single (s : client.Advice) (m : descriptor.Method) (p : request.Plan) (ceiling : policy.Ceiling) (it : request.Item) : client.Verdict → Prop :=
  Pick (Beyond ceiling (p.operation.val ++ it.checks.val)) (· = .DenyCeiling)
    (Pick (p.invalid = true ∨ it.invalid = true ∨ Unnamed it ∨ it.checks.val = []) (· = .Defer)
      (Evaluated s m (p.operation.val ++ it.checks.val) ceiling s.now))

/-- Every check of the call, its items' included. -/
def AllChecks (p : request.Plan) : List request.Check := p.operation.val ++ p.items.val.flatMap (·.checks.val)

/-- What each item would ask for, when the call has none. -/
def BlankChecks (p : request.Plan) : List request.Check :=
  match p.blank with
  | some blank => blank.checks.val
  | none => []

/-- One verdict for the whole call. An empty batch is never allowed: only its refusals are certain. What its items would ask for is
    held against the ceiling, and otherwise left to the server, as there is no item to bind it to. -/
def Whole (s : client.Advice) (m : descriptor.Method) (p : request.Plan) (ceiling : policy.Ceiling) : client.Verdict → Prop :=
  Pick (Beyond ceiling (AllChecks p ++ BlankChecks p)) (· = .DenyCeiling)
    (Pick (p.invalid = true ∨ (∃ it ∈ p.items.val, Unnamed it) ∨ BlankChecks p ≠ [] ∨ AllChecks p = []) (· = .Defer) fun v =>
      ∃ w, Evaluated s m (AllChecks p) ceiling s.now w ∧ v = if p.blank ≠ none ∧ w = .Allow then .Defer else w)

/-- What a plan asks, a name left open counting once for each of its candidate ranges. -/
def Breadth (cs : List request.Check) : Nat := (cs.map width).sum

theorem breadth_append (a b : List request.Check) : Breadth (a ++ b) = Breadth a + Breadth b := by simp [Breadth]

/-- What a plan owes the evaluator: parsed checks, and room for them and their candidate ranges all together. -/
structure Ready (p : request.Plan) : Prop where
  operation : ∀ c ∈ p.operation.val, Askable c
  items : ∀ it ∈ p.items.val, ∀ c ∈ it.checks.val, Askable c
  room : (AllChecks p ++ BlankChecks p).length < UScalarTy.Usize.size
  breadth : Breadth (AllChecks p) < UScalarTy.Usize.size

theorem settled_width {cs : List request.Check} (h : ∀ c ∈ cs, Settled c.address) : Breadth cs = cs.length := by
  unfold Breadth
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have one : width c = 1 := by
      unfold width
      cases a : c.address with
      | Missing ps => exact (h c List.mem_cons_self ps a).elim
      | _ => rfl
    rw [List.map_cons, List.sum_cons, one, ih fun c m => h c (List.mem_cons_of_mem _ m), List.length_cons]; omega

theorem evaluate (s : client.Advice) (clean : Clean s.history.val) (m : descriptor.Method) (cs : Slice request.Check) (ceiling : policy.Ceiling)
    (ready : ∀ c ∈ cs.val, Askable c) (room : Breadth cs.val < UScalarTy.Usize.size) :
    ∃ v, client.Advice.evaluate_checks s m cs ceiling s.now = .ok v ∧ Evaluated s m cs.val ceiling s.now v :=
  evaluate_checks s clean m cs ceiling s.now ready room

theorem item_checks_le {its : List request.Item} {it} (m : it ∈ its) : it.checks.val.length ≤ (its.flatMap (·.checks.val)).length := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem m
  simp only [List.flatMap_append, List.flatMap_cons, List.length_append]; omega

theorem item_breadth_le {its : List request.Item} {it} (m : it ∈ its) : Breadth it.checks.val ≤ Breadth (its.flatMap (·.checks.val)) := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem m
  simp only [List.flatMap_append, List.flatMap_cons, breadth_append]; omega

theorem empty_vec {α : Type} (v : Vec α) : Tests (alloc.vec.Vec.is_empty v) (v.val = []) := by
  refine ⟨_, rfl, ?_⟩
  simp

theorem partial_item (s : client.Advice) (clean : Clean s.history.val) (m : descriptor.Method) (p : request.Plan) (ready : Ready p) (it : request.Item)
    (mem : it ∈ p.items.val) (ceiling : policy.Ceiling) :
    ∃ v, client.Advice.partial_item_verdict s m p it ceiling s.now = .ok v ∧ Single s m p ceiling it v := by
  have room := ready.room
  have le := item_checks_le mem
  simp only [AllChecks, List.length_append] at room
  obtain ⟨a, first, ea⟩ := push_checks (Vec.new _) p.operation (by have := p.operation.bound; simpa [Vec.new] using this)
  replace ea : a.val = p.operation.val := by simpa [Vec.new] using ea
  obtain ⟨all, second, eq⟩ := push_checks a it.checks (by rw [ea]; omega)
  rw [ea] at eq
  obtain ⟨b, over, beyond⟩ := ceiling_denies all ceiling
  obtain ⟨u, un, unnamed⟩ := is_unnamed it
  obtain ⟨e, em, empty⟩ := empty_vec it.checks
  have wide := ready.breadth
  have part := item_breadth_le mem
  simp only [AllChecks, breadth_append] at wide
  obtain ⟨v, run, law⟩ := evaluate s clean m all ceiling (fun c m => by
    rw [eq] at m; exact (List.mem_append.mp m).elim (ready.operation c) (ready.items it mem c)) (by rw [eq, breadth_append]; omega)
  rw [eq] at beyond law
  unfold client.Advice.partial_item_verdict client.combined_checks
  simp only [Vec.deref_eq, first, second, over, bind_ok]
  cases b with
  | true => exact ⟨_, rfl, .inl ⟨beyond.mp rfl, rfl⟩⟩
  | false =>
  have within : ¬ Beyond ceiling (p.operation.val ++ it.checks.val) := fun h => Bool.noConfusion (beyond.mpr h)
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases i1 : p.invalid = true
  · exact ⟨_, by rw [ite_eq_left i1], .inr ⟨within, .inl ⟨.inl i1, rfl⟩⟩⟩
  by_cases i2 : it.invalid = true
  · exact ⟨_, by rw [ite_eq_right i1, ite_eq_left i2], .inr ⟨within, .inl ⟨.inr (.inl i2), rfl⟩⟩⟩
  rw [ite_eq_right i1, ite_eq_right i2, un, bind_ok]
  by_cases i3 : u = true
  · exact ⟨_, by rw [ite_eq_left i3], .inr ⟨within, .inl ⟨.inr (.inr (.inl (unnamed.mp i3))), rfl⟩⟩⟩
  rw [ite_eq_right i3, em, bind_ok]
  by_cases i4 : e = true
  · exact ⟨_, by rw [ite_eq_left i4], .inr ⟨within, .inl ⟨.inr (.inr (.inr (empty.mp i4))), rfl⟩⟩⟩
  refine ⟨v, by rw [ite_eq_right i4]; exact run, .inr ⟨within, .inr ⟨?_, law⟩⟩⟩
  rintro (h | h | h | h)
  · exact i1 h
  · exact i2 h
  · exact i3 (unnamed.mpr h)
  · exact i4 (empty.mpr h)

theorem partial_items (s : client.Advice) (clean : Clean s.history.val) (m : descriptor.Method) (p : request.Plan) (ready : Ready p) (ceiling : policy.Ceiling) :
    ∃ vs, client.Advice.partial_item_verdicts s m p ceiling s.now = .ok vs ∧ List.Forall₂ (Single s m p ceiling) p.items.val vs.val := by
  obtain ⟨vs, run, ys, each, eq⟩ := index_map p.items
    (fun st => client.Advice.partial_item_verdicts_loop.body s.catalog s.history s.now s.maximum m p ceiling s.now st.1 st.2)
    (Single s m p ceiling) (Vec.new _) (by have := p.items.bound; simpa [Vec.new] using this)
    (fun v i h => by
      have h : ¬ i < alloc.vec.Vec.len p.items := h
      simp only [client.Advice.partial_item_verdicts_loop.body, h, ↓reduceIte])
    (fun v i it h mem at_ => by
      obtain ⟨w, run, law⟩ := partial_item s clean m p ready it mem ceiling
      have run : client.Advice.partial_item_verdict { catalog := s.catalog, history := s.history, now := s.now, maximum := s.maximum } m p it ceiling s.now = .ok w := run
      have h : i < alloc.vec.Vec.len p.items := h
      refine ⟨w, law, ?_⟩
      simp only [client.Advice.partial_item_verdicts_loop.body, h, ↓reduceIte, Vec.index_usize_eq, Vec.deref_eq, at_, bind_ok, run])
  refine ⟨vs, run, ?_⟩
  rw [eq]; simpa [Vec.new] using each

theorem filled_items (v : client.Verdict) (n : Std.Usize) :
    ∃ vs, client.filled_items v n (⟨0, by decide⟩ : Std.Usize) = .ok vs ∧ vs.val = List.replicate n.val v := by
  unfold client.filled_items client.filled_items_loop
  refine total (loop_total (body := fun s : Vec client.Verdict × Std.Usize => client.filled_items_loop.body v n s.1 s.2)
    (fun s => s.2.val ≤ n.val ∧ s.1.val = List.replicate s.2.val v) (fun s => n.val - s.2.val) (fun vs => vs.val = List.replicate n.val v) ?_ _
    ⟨Nat.zero_le _, rfl⟩ (by change n.val - 0 < UScalarTy.Usize.size - 0; have := n.bound; omega)) trivial
  rintro ⟨vs, i⟩ ⟨le, eq⟩
  dsimp only at le eq
  refine total_iff.mpr fun _ => ?_
  have bound := n.bound
  by_cases lt : i.val < n.val
  · have h : i < n := lt
    let w : Vec client.Verdict := ⟨vs.val ++ [v], by simp [eq]; omega⟩
    let j : Std.Usize := ⟨i.val + 1, by omega⟩
    have push : alloc.vec.Vec.push vs v = .ok w := Vec.push_eq_ok_iff.mpr rfl
    have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := UScalar.add_eq_ok_iff.mpr rfl
    refine ⟨.cont (w, j), by simp only [client.filled_items_loop.body, h, ↓reduceIte, push, add, bind_ok], ⟨lt, ?_⟩, by change _ - (i.val + 1) < _ - i.val; omega⟩
    change vs.val ++ [v] = List.replicate (i.val + 1) v
    rw [eq, List.replicate_succ']
  · have h : ¬ i < n := lt
    refine ⟨.done vs, by simp only [client.filled_items_loop.body, h, ↓reduceIte], ?_⟩
    change vs.val = List.replicate n.val v
    rw [eq, show i.val = n.val by omega]

theorem gather (p : request.Plan) (room : (AllChecks p).length < UScalarTy.Usize.size) (start : Vec request.Check) (eq : start.val = p.operation.val) (ok : Bool) :
    ∃ r, client.Advice.atomic_batch_verdict_loop p.items start ok (⟨0, by decide⟩ : Std.Usize) = .ok r ∧
      r.1.val = AllChecks p ∧ (r.2 = true ↔ ok = true ∧ ∀ it ∈ p.items.val, ¬ Unnamed it) := by
  have fits := p.items.bound
  refine total (loop_total (body := fun s : Vec request.Check × Bool × Std.Usize => client.Advice.atomic_batch_verdict_loop.body p.items s.1 s.2.1 s.2.2)
    (fun s => s.2.2.val ≤ p.items.val.length ∧ s.1.val = p.operation.val ++ (p.items.val.take s.2.2.val).flatMap (·.checks.val) ∧
      (s.2.1 = true ↔ ok = true ∧ ∀ it ∈ p.items.val.take s.2.2.val, ¬ Unnamed it))
    (fun s => p.items.val.length - s.2.2.val) _ ?_ (start, ok, ⟨0, by decide⟩) ⟨Nat.zero_le _, by simp [eq], by simp⟩
    (by change p.items.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro ⟨cs, good, i⟩ ⟨le, sum, law⟩
  dsimp only at le sum law
  refine total_iff.mpr fun _ => ?_
  by_cases lt : i.val < p.items.val.length
  case neg =>
    have h : ¬ i < alloc.vec.Vec.len p.items := by change ¬ i.val < (alloc.vec.Vec.len p.items).val; rwa [Vec.len_val]
    rw [List.take_of_length_le (by omega)] at sum law
    exact ⟨.done (cs, good), by simp only [client.Advice.atomic_batch_verdict_loop.body, h, ↓reduceIte], sum, law⟩
  have h : i < alloc.vec.Vec.len p.items := by change i.val < (alloc.vec.Vec.len p.items).val; rwa [Vec.len_val]
  have at_ : Slice.index_usize p.items i = .ok p.items.val[i.val] := Slice.index_usize_of_lt p.items i lt
  have taken : p.items.val.take (i.val + 1) = p.items.val.take i.val ++ [p.items.val[i.val]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem lt]; rfl
  have within : ((p.items.val.take (i.val + 1)).flatMap (·.checks.val)).length ≤ (p.items.val.flatMap (·.checks.val)).length := by
    conv_rhs => rw [← List.take_append_drop (i.val + 1) p.items.val]
    simp only [List.flatMap_append, List.length_append]; omega
  rw [taken] at within
  generalize p.items.val[i.val] = it at at_ taken within
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append] at within
  simp only [AllChecks, List.length_append] at room
  obtain ⟨b, un, unnamed⟩ := is_unnamed it
  obtain ⟨r, push, er⟩ := push_checks cs it.checks (by rw [sum, List.length_append]; omega)
  let j : Std.Usize := ⟨i.val + 1, by omega⟩
  have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := UScalar.add_eq_ok_iff.mpr rfl
  refine ⟨.cont (r, if b then false else good, j), ?_, ⟨lt, ?_, ?_⟩, by change _ - (i.val + 1) < _ - i.val; omega⟩
  · simp only [client.Advice.atomic_batch_verdict_loop.body, h, ↓reduceIte, Vec.index_usize_eq, Vec.deref_eq, at_, bind_ok, un]
    cases b <;> simp [push, add]
  · change r.val = p.operation.val ++ (p.items.val.take (i.val + 1)).flatMap (·.checks.val)
    rw [er, sum, taken]; simp
  · change _ ↔ ok = true ∧ ∀ it ∈ p.items.val.take (i.val + 1), ¬ Unnamed it
    rw [taken]
    cases b with
    | true => simp [unnamed.mp rfl]
    | false =>
      have named : ¬ Unnamed it := fun h => Bool.noConfusion (unnamed.mpr h)
      simp only [Bool.false_eq_true, ↓reduceIte, law, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨a, all⟩; exact ⟨a, fun x m => m.elim (all x) fun e => e ▸ named⟩
      · rintro ⟨a, all⟩; exact ⟨a, fun x m => all x (.inl m)⟩

/-- What is said once the checks are gathered: the ceiling first, then whether the call can be bound, then the rules. -/
private theorem settled (s : client.Advice) (clean : Clean s.history.val) (m : descriptor.Method) (p : request.Plan) (ready : Ready p) (ceiling : policy.Ceiling)
    {all : Vec request.Check} {good : Bool} (eq : all.val = AllChecks p ++ BlankChecks p)
    (law : good = true ↔ (p.invalid = false ∧ ∀ it ∈ p.items.val, ¬ Unnamed it) ∧ BlankChecks p = []) :
    ∃ v, (do
      let b ← client.ceiling_denies all.deref ceiling (⟨0, by decide⟩ : Std.Usize)
      if b then .ok .DenyCeiling
      else if good then do
        let none_ ← alloc.vec.Vec.is_empty all
        if none_ then .ok .Defer
        else do
          let verdict ← client.Advice.evaluate_checks s m all.deref ceiling s.now
          if core.option.Option.is_some p.blank then do
            let allow ← client.Verdict.Insts.CoreCmpPartialEqVerdict.eq verdict .Allow
            if allow then .ok .Defer else .ok verdict
          else .ok verdict
      else .ok .Defer : Result client.Verdict) = .ok v ∧ Whole s m p ceiling v := by
  obtain ⟨b, over, beyond⟩ := ceiling_denies all ceiling
  rw [eq] at beyond
  simp only [Vec.deref_eq, over, bind_ok]
  cases b with
  | true => exact ⟨_, rfl, .inl ⟨beyond.mp rfl, rfl⟩⟩
  | false =>
  have within : ¬ Beyond ceiling (AllChecks p ++ BlankChecks p) := fun h => Bool.noConfusion (beyond.mpr h)
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases good with
  | false =>
    refine ⟨.Defer, rfl, .inr ⟨within, .inl ⟨?_, rfl⟩⟩⟩
    apply Classical.byContradiction
    intro no
    refine Bool.noConfusion (law.mpr ⟨⟨?_, fun it m u => no (.inr (.inl ⟨it, m, u⟩))⟩, Classical.byContradiction fun h => no (.inr (.inr (.inl h)))⟩)
    cases i : p.invalid
    · rfl
    · exact (no (.inl i)).elim
  | true =>
  obtain ⟨⟨valid, named⟩, bare⟩ := law.mp rfl
  rw [bare, List.append_nil] at eq
  obtain ⟨e, em, empty⟩ := empty_vec all
  obtain ⟨w, run, found⟩ := evaluate s clean m all ceiling (fun c m => by
    rw [eq] at m
    rcases List.mem_append.mp m with m | m
    · exact ready.operation c m
    · obtain ⟨it, mi, m⟩ := List.mem_flatMap.mp m; exact ready.items it mi c m) (by rw [eq]; exact ready.breadth)
  rw [eq] at found empty
  simp only [↓reduceIte, em, bind_ok]
  cases e with
  | true => exact ⟨.Defer, rfl, .inr ⟨within, .inl ⟨.inr (.inr (.inr (empty.mp rfl))), rfl⟩⟩⟩
  | false =>
  have proper : ¬ (p.invalid = true ∨ (∃ it ∈ p.items.val, Unnamed it) ∨ BlankChecks p ≠ [] ∨ AllChecks p = []) := by
    rintro (h | ⟨it, m, u⟩ | h | h)
    · rw [h] at valid; cases valid
    · exact named it m u
    · exact h bare
    · exact Bool.noConfusion (empty.mpr h)
  simp only [Bool.false_eq_true, ↓reduceIte, run, bind_ok, verdict_is, core.option.Option.is_some]
  refine ⟨if p.blank ≠ none ∧ w = .Allow then .Defer else w, ?_, .inr ⟨within, .inr ⟨proper, w, found, rfl⟩⟩⟩
  cases p.blank with
  | none => simp
  | some _ => by_cases h : w = .Allow <;> simp [h]

theorem atomic (s : client.Advice) (clean : Clean s.history.val) (m : descriptor.Method) (p : request.Plan) (ready : Ready p) (ceiling : policy.Ceiling) :
    ∃ v, client.Advice.atomic_batch_verdict s m p ceiling s.now = .ok v ∧ Whole s m p ceiling v := by
  obtain ⟨a, first, ea⟩ := push_checks (Vec.new _) p.operation (by have := p.operation.bound; simpa [Vec.new] using this)
  replace ea : a.val = p.operation.val := by simpa [Vec.new] using ea
  have room := ready.room
  rw [List.length_append] at room
  obtain ⟨⟨some_, fine⟩, walk, sum, bound⟩ := gather p (by omega) a ea (Bool.not p.invalid)
  dsimp only at sum bound
  have valid : (Bool.not p.invalid) = true ↔ p.invalid = false := by cases p.invalid <;> decide
  rw [valid] at bound
  have last := fun {all good} => settled s clean m p ready ceiling (all := all) (good := good)
  unfold BlankChecks at last room
  unfold client.Advice.atomic_batch_verdict
  simp only [Vec.deref_eq, first, walk, bind_ok]
  cases blank : p.blank with
  | none =>
    rw [blank] at last
    exact last (by rw [sum]; exact (List.append_nil _).symm) (by simp only [and_true]; exact bound)
  | some it =>
    rw [blank] at last room
    dsimp only at last room ⊢
    obtain ⟨n, none_, iff⟩ := empty_vec it.checks
    cases n with
    | true =>
      have nil := iff.mp rfl
      simp only [none_, bind_ok, ↓reduceIte]
      exact last (by rw [sum, nil, List.append_nil]) (by simp only [nil, and_true]; exact bound)
    | false =>
      obtain ⟨more, push, grown⟩ := push_checks some_ it.checks (by rw [sum]; exact room)
      simp only [none_, push, bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact last (all := more) (good := false) (by rw [grown, sum]) ⟨nofun, fun h => iff.mpr h.2⟩

/-! ## Whether the method can be called at all -/

/-- Some requirement that always applies asks for a permission outside the ceiling. -/
def Capped (m : descriptor.Method) (ceiling : policy.Ceiling) : Prop :=
  ∃ r ∈ m.requirements.val, r.condition = none ∧ ¬ Selectors.Permits ceiling r.permission

/-- Why a method is not offered whatever its request says; `none` if it may be. -/
def Barred (m : descriptor.Method) (ceiling : policy.Ceiling) : Option client.Unavailable → Prop :=
  match m.disposition with
  | .Requirements => Pick (Capped m ceiling) (· = some .Ceiling) (Pick (Selectors.ReadOnly ceiling ∧ m.effect ≠ .ReadOnly) (· = some .Effect) (· = none))
  | .HandlerPolicy _ => Pick (Selectors.ReadOnly ceiling ∧ m.effect ≠ .ReadOnly) (· = some .Effect) (· = none)
  | .Unimplemented => (· = some .Unimplemented)
  | .Undeclared => Pick (Selectors.ReadOnly ceiling) (· = some .Effect) (· = none)

def answer : Option client.Unavailable → core.result.Result Unit client.Unavailable
  | none => .Ok ()
  | some u => .Err u

theorem capped (m : descriptor.Method) (ceiling : policy.Ceiling) :
    Tests (client.unconditional_ceiling_denies m ceiling (⟨0, by decide⟩ : Std.Usize)) (Capped m ceiling) := by
  refine index_any m.requirements _ _ (fun i h => ?_) fun i r h _ at_ => ?_
  · have h : ¬ i < alloc.vec.Vec.len m.requirements := h
    simp only [client.unconditional_ceiling_denies_loop.body, h, ↓reduceIte]
  have h : i < alloc.vec.Vec.len m.requirements := h
  obtain ⟨b, run, law⟩ := Selectors.permits textEquality ceiling r.permission
  simp only [client.unconditional_ceiling_denies_loop.body, h, ↓reduceIte, Vec.index_usize_eq, Vec.deref_eq, at_, bind_ok, core.option.Option.is_none]
  cases c : r.condition with
  | some _ => exact ⟨false, by simp, by simp⟩
  | none => exact ⟨!b, by rw [← law]; cases b <;> simp, by simp only [Option.isNone_none, ↓reduceIte, run, bind_ok]; cases b <;> simp⟩

theorem availability (m : descriptor.Method) (ceiling : policy.Ceiling) :
    ∃ w, client.Method.availability m ceiling = .ok (answer w) ∧ Barred m ceiling w := by
  obtain ⟨c, cap, capLaw⟩ := capped m ceiling
  obtain ⟨r, read, readLaw⟩ := Selectors.read_only ceiling
  obtain ⟨e, eff, effLaw⟩ := Selectors.method_effect_ne m.effect .ReadOnly
  unfold client.Method.availability Barred
  have both : (r = true ∧ e = true) ↔ (Selectors.ReadOnly ceiling ∧ m.effect ≠ .ReadOnly) := and_congr readLaw effLaw
  cases m.disposition <;> simp only [cap, read, eff, bind_ok]
  · cases c with
    | true => exact ⟨some .Ceiling, rfl, .inl ⟨capLaw.mp rfl, rfl⟩⟩
    | false =>
      have free : ¬ Capped m ceiling := fun h => Bool.noConfusion (capLaw.mpr h)
      cases r <;> cases e
      case true.true => exact ⟨some .Effect, rfl, .inr ⟨free, .inl ⟨both.mp ⟨rfl, rfl⟩, rfl⟩⟩⟩
      all_goals exact ⟨none, rfl, .inr ⟨free, .inr ⟨fun h => by have := both.mpr h; simp at this, rfl⟩⟩⟩
  · cases r <;> cases e
    case true.true => exact ⟨some .Effect, rfl, .inl ⟨both.mp ⟨rfl, rfl⟩, rfl⟩⟩
    all_goals exact ⟨none, rfl, .inr ⟨fun h => by have := both.mpr h; simp at this, rfl⟩⟩
  · exact ⟨some .Unimplemented, rfl, rfl⟩
  · cases r with
    | true => cases e <;> exact ⟨some .Effect, rfl, .inl ⟨readLaw.mp rfl, rfl⟩⟩
    | false => exact ⟨none, rfl, .inr ⟨fun h => Bool.noConfusion (readLaw.mpr h), rfl⟩⟩

/-! ## The offer -/

/-- The items of this batch succeed or fail apart. -/
def Apart (m : descriptor.Method) (p : request.Plan) : Prop := p.partial = true ∨ ∃ b, m.batch = some b ∧ b.partial = .Always

/-- The call's own checks come first; if they settle it, every item shares their verdict. -/
def Items (s : client.Advice) (m : descriptor.Method) (p : request.Plan) (ceiling : policy.Ceiling) (o : client.Offer) : Prop :=
  ∃ v, Pick (p.operation.val = []) (· = .Allow) (Evaluated s m p.operation.val ceiling s.now) v ∧
    Pick (v = .Defer) (· = .Atomic .Defer) (Pick (v = .DenyPolicy ∨ v = .DenyCeiling)
      (fun o => ∃ vs, vs.val = List.replicate p.items.val.length v ∧ o = .Partial v vs)
      (Pick (p.items.val = []) (· = .Atomic .Defer) fun o => ∃ vs, List.Forall₂ (Single s m p ceiling) p.items.val vs.val ∧ o = .Partial v vs)) o

def Planned (s : client.Advice) (m : descriptor.Method) (p : request.Plan) (ceiling : policy.Ceiling) : client.Offer → Prop :=
  Pick (Apart m p) (Items s m p ceiling) fun o => ∃ v, Whole s m p ceiling v ∧ o = .Atomic v

/-- Aliases that may be used with this catalog: each spelling once, and each target a resource. -/
def Usable (cat : descriptor.Catalog) : alias.Aliases → Prop
  | .Verified entries => Alias.ValidForCatalog cat entries.val
  | .Advisory hints => Alias.ValidHints cat hints.val

/-- What a method that may be offered says of this call: the plan's verdicts, or the server's to decide. -/
def Carried (under : alias.Aliases) (s : client.Advice) (m : descriptor.Method) (call : request.Call) (ceiling : policy.Ceiling) (out : core.result.Result client.Offer client.Unavailable) : Prop :=
  match m.disposition with
  | .Requirements => Pick (¬ Usable s.catalog under) (· = .Ok (.Atomic .Defer)) (fun out => ∃ plan, FullBodyUnder JsonBody s.catalog m call under plan ∧
    match plan with
    | none => out = .Ok (.Atomic .Defer)
    | some p => ∃ o, Planned s m p ceiling o ∧ out = .Ok o) out
  | _ => out = .Ok (.Atomic .Defer)

def Answered (under : alias.Aliases) (s : client.Advice) (m : descriptor.Method) (call : request.Call) (ceiling : policy.Ceiling) :
    Option client.Unavailable → core.result.Result client.Offer client.Unavailable → Prop
  | some u => (· = .Err u)
  | none => Carried under s m call ceiling

/-- **§4.4, the client's offer for a call**, under what it knows of the call's aliases. -/
def OfferedUnder (under : alias.Aliases) (s : client.Advice) (call : request.Call) (ceiling : policy.Ceiling) (out : core.result.Result client.Offer client.Unavailable) : Prop :=
  ∃ found, Scan.Lookup (fun m => m.rpc = call.rpc) s.catalog.methods.val found ∧
    match found with
    | none => Pick (Selectors.ReadOnly ceiling) (· = .Err .Effect) (· = .Ok (.Atomic .Defer)) out
    | some m => ∃ w, Barred m ceiling w ∧ Answered under s m call ceiling w out

/-- With no hints, the call is taken as the server takes it with no aliases. -/
abbrev Offered := OfferedUnder Hintless.Plainly

/-- The client's descriptors were read from bytes it was given. -/
structure Described (c : descriptor.Catalog) : Prop where
  read : ∃ bytes service tags advisory lite, SchemaRules.CatalogMeaning SchemaRules.MethodReaders bytes service tags advisory lite (.Ok c)
  resident : Resident c

theorem Described.indexed {c : descriptor.Catalog} (h : Described c) : NameTables.Indexed c.schema := by
  obtain ⟨⟨_, _, _, _, _, desc⟩, _⟩ := h
  exact (SchemaRules.catalog_facts desc).2.2.2.indexed

theorem no_targets : PlanNames.Targets (.Verified (Vec.new _)) := fun _ _ _ h => by simp [Vec.new] at h

theorem no_hint_targets : PlanNames.Targets Hintless.Hintless := fun _ _ h => by simp [Vec.new] at h

theorem no_hints (cat : descriptor.Catalog) : Alias.ValidHints cat (Vec.new alias.AliasHint).val := fun i h at_ => by simp [Vec.new] at at_

theorem no_aliases (cat : descriptor.Catalog) : Alias.ValidForCatalog cat (Vec.new alias.Alias).val := fun i h at_ => by simp [Vec.new] at at_

theorem read_of_run {x : Result (core.result.Result request.Plan wire.DecodeError)} {P : Option request.Plan → Prop} {p}
    (h : Gives Enforcement.Decoded x P) (run : x = .ok (.Ok p)) : P (some p) := by
  obtain ⟨_, plan, e, dec, law⟩ := h
  cases e.symm.trans run
  cases dec
  exact (law _).mpr rfl

/-- Every plan of a described method, under aliases that name resources, holds fewer checks than a list can. -/
theorem plan_count {c : descriptor.Catalog} {d call under p} (known : Described c) (mem : d ∈ c.methods.val)
    (targets : PlanNames.Targets under) (made : FullBodyUnder JsonBody c d call under (some p)) : (AllChecks p ++ BlankChecks p).length < UScalarTy.Usize.size := by
  have := known.indexed
  obtain ⟨⟨_, _, _, _, _, desc⟩, live⟩ := known
  have facts := (SchemaRules.catalog_facts desc).2.2.2
  obtain ⟨paths, named⟩ := catalog_method_inputs desc d mem
  obtain ⟨m, reads, base, made, hfin⟩ := made
  obtain ⟨opEq, itEq, sumEq⟩ := Enforcement.finalized_counts hfin
  obtain ⟨few, count, _, total, spare⟩ := full_plan_counts facts live mem (reads_body_sound (fun _ _ r => json_sound r) reads) targets paths named made
  have reqs := (facts.methods d mem).1
  have guards : WriterGuards d ≤ 16777216 := by
    unfold WriterGuards
    cases w : d.writer with
    | none => exact Nat.zero_le _
    | some w' => exact ((facts.methods d mem).2.2.1 w' w).2.1
  have product : base.items.val.length * (2 * d.requirements.val.length + 4 * WriterGuards d) ≤ 268435456 * (6 * 16777216) :=
    Nat.mul_le_mul count (by omega)
  have sum : (p.items.val.flatMap (·.checks.val)).length = Enforcement.CheckCount p.items.val := by
    unfold Enforcement.CheckCount; rw [List.length_flatMap]
  have blank : (BlankChecks p).length ≤ 2 * d.requirements.val.length + 4 * WriterGuards d := by
    unfold BlankChecks
    cases here : p.blank with
    | none => exact Nat.zero_le _
    | some it => exact spare it ((Enforcement.finalized_blank hfin).symm.trans here)
  unfold AllChecks
  rw [List.length_append, List.length_append, sum, opEq, sumEq]
  have : 16777216 + 2 * 16777216 + 268435456 * (6 * 16777216) + 6 * 16777216 < UScalarTy.Usize.size := by decide
  omega

/-- **A plan bound under any hints is one the client can evaluate**, given room for the ranges its checks hold. -/
theorem plan_ready {c : descriptor.Catalog} {d call hints p} (known : Described c) (mem : d ∈ c.methods.val)
    (targets : PlanNames.Targets (.Advisory hints)) (run : request.bind_with_aliases c d call (.Advisory hints) = .ok (.Ok p))
    (made : FullBodyUnder JsonBody c d call (.Advisory hints) (some p)) (fits : Breadth (AllChecks p) < UScalarTy.Usize.size) : Ready p := by
  have := known.indexed
  have count := plan_count known mem targets made
  obtain ⟨⟨_, _, _, _, _, desc⟩, live⟩ := known
  have facts := (SchemaRules.catalog_facts desc).2.2.2
  obtain ⟨paths, named⟩ := catalog_method_inputs desc d mem
  have safe := bind_full_input facts live mem targets paths named (fun _ _ r => json_sound r) made
  obtain ⟨setOp, setItems⟩ := PlanAddresses.bind_call (AliasRanges.hinted targets) c d call run
  have ask {k : request.Check} (h : Enforcement.CheckInput k) (set : Utf8Valid k.supplied.bytes.val → AliasRanges.Open k.supplied k.address) : Askable k :=
    ⟨h.text, fun ps e => (set h.text ps e).1, fun p a => (h.wild p a).slim, fun ps e p m => Nat.lt_of_le_of_lt ((set h.text ps e).2 p m) (by decide)⟩
  exact ⟨fun k m => ask (safe.operation k m) (setOp k m), fun it mi k m => ask (safe.items it mi k m) (setItems it mi k m), count, fits⟩

/-- A server with no aliases and a client with no hints read a call alike. -/
theorem hintless_body {c : descriptor.Catalog} (known : Described c) {d} (mem : d ∈ c.methods.val) (call : request.Call) (plan) :
    FullBodyUnder JsonBody c d call Hintless.Hintless plan ↔ FullBodyUnder JsonBody c d call Hintless.Plainly plan := by
  have := known.indexed
  obtain ⟨⟨_, _, _, _, _, desc⟩, live⟩ := known
  have facts := (SchemaRules.catalog_facts desc).2.2.2
  obtain ⟨paths, named⟩ := catalog_method_inputs desc d mem
  have read (under) (targets : PlanNames.Targets under) := bind_full_exact facts live d mem call under targets paths named JsonBody
    (fun _ => json_exact c.schema d call.body) (fun _ _ reads => json_sound reads)
  have a := read Hintless.Hintless no_hint_targets
  rw [Hintless.bind_with_aliases] at a
  obtain ⟨_, x, run, dec, law⟩ := a
  obtain ⟨_, y, run', dec', law'⟩ := read Hintless.Plainly no_targets
  cases run.symm.trans run'
  cases dec <;> cases dec' <;> exact (law plan).trans (law' plan).symm

theorem hintless_offer {s : client.Advice} {call ceiling out} (known : Described s.catalog) (h : OfferedUnder Hintless.Hintless s call ceiling out) :
    Offered s call ceiling out := by
  have := known.indexed
  obtain ⟨found, first, h⟩ := h
  refine ⟨found, first, ?_⟩
  cases found with
  | none => exact h
  | some m =>
  have mem : m ∈ s.catalog.methods.val := by
    have hit := first
    rw [Scan.Lookup] at hit
    exact hit.mem
  obtain ⟨w, barred, h⟩ := h
  refine ⟨w, barred, ?_⟩
  cases w with
  | some u => exact h
  | none =>
  simp only [Answered, Carried] at h ⊢
  cases d : m.disposition <;> simp only [d] at h ⊢
  case Requirements =>
    rcases h with ⟨bad, _⟩ | ⟨_, plan, bound, h⟩
    · exact (bad (no_hints _)).elim
    · exact .inr ⟨fun no => no (no_aliases _), plan, (hintless_body known mem call plan).mp bound, h⟩
  all_goals exact h

/-- **The client's offer is defined for every call and any hints, and is exactly this.** The plan and
    its candidate ranges are held at once, so they are no more than memory can hold. -/
theorem offer_with_aliases (s : client.Advice) (known : Described s.catalog) (clean : Clean s.history.val) (call : request.Call) (ceiling : policy.Ceiling)
    (hints : Slice alias.AliasHint) (targets : PlanNames.Targets (.Advisory hints)) (fits : Alias.ValidHints s.catalog hints.val → ∀ m ∈ s.catalog.methods.val, ∀ p,
      request.bind_with_aliases s.catalog m call (.Advisory hints) = .ok (.Ok p) → Breadth (AllChecks p) < UScalarTy.Usize.size) :
    ∃ out, client.Advice.offer_with_aliases s call ceiling hints = .ok out ∧ OfferedUnder (.Advisory hints) s call ceiling out := by
  have := known.indexed
  unfold client.Advice.offer_with_aliases
  obtain ⟨found, look, first⟩ := Lookup.rpc s.catalog call.rpc
  obtain ⟨r, read, readLaw⟩ := Selectors.read_only ceiling
  simp only [look, bind_ok, read]
  cases found with
  | none =>
    cases r with
    | true => exact ⟨_, rfl, none, first, .inl ⟨readLaw.mp rfl, rfl⟩⟩
    | false => exact ⟨_, rfl, none, first, .inr ⟨fun h => Bool.noConfusion (readLaw.mpr h), rfl⟩⟩
  | some m =>
  have mem : m ∈ s.catalog.methods.val := by
    have hit := first
    rw [Scan.Lookup] at hit
    exact hit.mem
  obtain ⟨w, avail, barred⟩ := availability m ceiling
  have carry {w : Option client.Unavailable} (barred : Barred m ceiling w) {x : Result (core.result.Result client.Offer client.Unavailable)}
      (h : ∃ out, x = .ok out ∧ Answered (.Advisory hints) s m call ceiling w out) :
      ∃ out, x = .ok out ∧ OfferedUnder (.Advisory hints) s call ceiling out := h.imp fun out h => ⟨h.1, some m, first, w, barred, h.2⟩
  refine carry barred ?_
  simp only [avail, bind_ok]
  cases w with
  | some u => exact ⟨_, rfl, rfl⟩
  | none =>
  unfold Answered Carried
  simp only [answer, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  cases disp : m.disposition with
  | Unimplemented => unfold Barred at barred; rw [disp] at barred; cases barred
  | HandlerPolicy _ => exact ⟨_, rfl, rfl⟩
  | Undeclared => exact ⟨_, rfl, rfl⟩
  | Requirements =>
  obtain ⟨ok, valid, validLaw⟩ := Alias.hints_iff s.catalog hints
  simp only [valid, bind_ok]
  cases ok with
  | false => exact ⟨_, rfl, .inl ⟨fun h => Bool.noConfusion (validLaw.mpr h), rfl⟩⟩
  | true =>
  have usable := validLaw.mp rfl
  simp only [↓reduceIte]
  have ⟨⟨_, _, _, _, _, desc⟩, live⟩ := known
  obtain ⟨paths, named⟩ := catalog_method_inputs desc m mem
  obtain ⟨res, plan, bound, dec, law⟩ := bind_full_exact (SchemaRules.catalog_facts desc).2.2.2 live m mem call (.Advisory hints) targets paths named JsonBody
    (fun _ => json_exact s.catalog.schema m call.body) (fun _ _ reads => json_sound reads)
  have means := (law plan).mpr rfl
  simp only [bound, bind_ok]
  cases dec with
  | no => exact ⟨_, rfl, .inr ⟨fun no => no usable, none, means, rfl⟩⟩
  | @yes p =>
  have ready := plan_ready known mem targets bound means (fits usable m mem p bound)
  have settle {x : Result (core.result.Result client.Offer client.Unavailable)} (h : ∃ o, x = .ok (.Ok o) ∧ Planned s m p ceiling o) :
      ∃ out, x = .ok out ∧ Pick (¬ Usable s.catalog (.Advisory hints)) (· = .Ok (.Atomic .Defer)) (fun out => ∃ plan, FullBodyUnder JsonBody s.catalog m call (.Advisory hints) plan ∧
        match plan with | none => out = .Ok (.Atomic .Defer) | some p => ∃ o, Planned s m p ceiling o ∧ out = .Ok o) out :=
    h.elim fun o h => ⟨_, h.1, .inr ⟨fun no => no usable, some p, means, o, h.2, rfl⟩⟩
  refine settle ?_
  have parts := partial_items s clean m p ready ceiling
  have whole := atomic s clean m p ready ceiling
  have evaluated := evaluate s clean m p.operation ceiling ready.operation (by
    have := ready.breadth; simp only [AllChecks, breadth_append] at this; omega)
  obtain ⟨e, em, empty⟩ := empty_vec p.operation
  obtain ⟨e', em', empty'⟩ := empty_vec p.items
  have opened : ∃ v, (if e = true then Result.ok client.Verdict.Allow else client.Advice.evaluate_checks s m p.operation ceiling s.now) = .ok v ∧
      Pick (p.operation.val = []) (· = .Allow) (Evaluated s m p.operation.val ceiling s.now) v := by
    cases e with
    | true => exact ⟨_, rfl, .inl ⟨empty.mp rfl, rfl⟩⟩
    | false => exact evaluated.imp fun v h => ⟨h.1, .inr ⟨fun n => Bool.noConfusion (empty.mpr n), h.2⟩⟩
  obtain ⟨v, op, opLaw⟩ := opened
  obtain ⟨vs, run, each⟩ := parts
  obtain ⟨w, all, wholeLaw⟩ := whole
  obtain ⟨fs, fill, filled⟩ := filled_items v (alloc.vec.Vec.len p.items)
  rw [Vec.len_val] at filled
  have together (apart : ¬ Apart m p) : ∃ o, Result.ok (core.result.Result.Ok (client.Offer.Atomic w) : core.result.Result client.Offer client.Unavailable) = .ok (.Ok o) ∧
      Planned s m p ceiling o := ⟨_, rfl, .inr ⟨apart, w, wholeLaw, rfl⟩⟩
  have separate (apart : Apart m p) : ∃ o, (if v = .Defer then Result.ok (.Ok (.Atomic .Defer)) else if v = .DenyPolicy then .ok (.Ok (.Partial v fs))
      else if v = .DenyCeiling then .ok (.Ok (.Partial v fs)) else if e' = true then .ok (.Ok (.Atomic .Defer))
      else .ok (.Ok (.Partial v vs)) : Result (core.result.Result client.Offer client.Unavailable)) = .ok (.Ok o) ∧ Planned s m p ceiling o := by
    suffices ∃ o, _ = Result.ok (core.result.Result.Ok o) ∧ Items s m p ceiling o from this.imp fun o h => ⟨h.1, .inl ⟨apart, h.2⟩⟩
    by_cases a : v = .Defer
    · exact ⟨_, ite_eq_left a, v, opLaw, .inl ⟨a, rfl⟩⟩
    rw [ite_eq_right a]
    by_cases b : v = .DenyPolicy
    · exact ⟨_, ite_eq_left b, v, opLaw, .inr ⟨a, .inl ⟨.inl b, fs, filled, rfl⟩⟩⟩
    rw [ite_eq_right b]
    by_cases c : v = .DenyCeiling
    · exact ⟨_, ite_eq_left c, v, opLaw, .inr ⟨a, .inl ⟨.inr c, fs, filled, rfl⟩⟩⟩
    rw [ite_eq_right c]
    have calm : ¬ (v = .DenyPolicy ∨ v = .DenyCeiling) := fun h => h.elim b c
    by_cases d : e' = true
    · exact ⟨_, ite_eq_left d, v, opLaw, .inr ⟨a, .inr ⟨calm, .inl ⟨empty'.mp d, rfl⟩⟩⟩⟩
    · exact ⟨_, ite_eq_right d, v, opLaw, .inr ⟨a, .inr ⟨calm, .inr ⟨fun n => d (empty'.mpr n), vs, each, rfl⟩⟩⟩⟩
  have shape (b : Option descriptor.Batch) (h : m.batch = b) : ({ m with disposition := .Requirements, batch := b } : descriptor.Method) = m := by
    rw [← disp, ← h]
  cases hb : m.batch with
  | none =>
    simp only [shape _ hb]
    by_cases q : p.partial = true
    · have := separate (.inl q)
      cases e with
      | true =>
        cases op
        simpa only [q, ↓reduceIte, em, bind_ok, verdict_is, decide_eq_true_eq, fill, em', run] using this
      | false =>
        have op : client.Advice.evaluate_checks s m p.operation ceiling s.now = .ok v := by simpa using op
        simpa only [q, ↓reduceIte, em, bind_ok, verdict_is, decide_eq_true_eq, fill, em', run, op, Vec.deref_eq, Bool.false_eq_true] using this
    · have := together fun h => h.elim q fun ⟨b, h, _⟩ => by rw [hb] at h; cases h
      simpa only [q, ↓reduceIte, bind_ok, Bool.false_eq_true, all] using this
  | some b =>
    obtain ⟨items, parent, hoisted, part, itemId⟩ := b
    cases part <;> simp only [shape _ hb]
    case Always =>
      have := separate (.inr ⟨_, hb, rfl⟩)
      have choice {x : Result (core.result.Result client.Offer client.Unavailable)} : (if p.partial = true then x else x) = x := by split <;> rfl
      cases e with
      | true =>
        cases op
        simpa only [choice, ↓reduceIte, em, bind_ok, verdict_is, decide_eq_true_eq, fill, em', run] using this
      | false =>
        have op : client.Advice.evaluate_checks s m p.operation ceiling s.now = .ok v := by simpa using op
        simpa only [choice, ↓reduceIte, em, bind_ok, verdict_is, decide_eq_true_eq, fill, em', run, op, Vec.deref_eq, Bool.false_eq_true] using this
    all_goals
      by_cases q : p.partial = true
      · have := separate (.inl q)
        cases e with
        | true =>
          cases op
          simpa only [q, ↓reduceIte, em, bind_ok, verdict_is, decide_eq_true_eq, fill, em', run] using this
        | false =>
          have op : client.Advice.evaluate_checks s m p.operation ceiling s.now = .ok v := by simpa using op
          simpa only [q, ↓reduceIte, em, bind_ok, verdict_is, decide_eq_true_eq, fill, em', run, op, Vec.deref_eq, Bool.false_eq_true] using this
      · have := together fun h => h.elim q fun ⟨b, h, always⟩ => by rw [hb] at h; cases h; cases always
        simpa only [q, ↓reduceIte, bind_ok, Bool.false_eq_true, all] using this

/-- **The client's offer is defined for every call, and is exactly this.** -/
theorem offer (s : client.Advice) (known : Described s.catalog) (clean : Clean s.history.val) (call : request.Call) (ceiling : policy.Ceiling) :
    ∃ out, client.Advice.offer s call ceiling = .ok out ∧ Offered s call ceiling out := by
  have := known.indexed
  have none_ : (Array.to_slice (Std.Array.empty alias.AliasHint)) = (Vec.new alias.AliasHint) := Slice.val_inj rfl
  unfold client.Advice.offer
  simp only [lift, bind_ok, none_]
  obtain ⟨out, run, law⟩ := offer_with_aliases s known clean call ceiling (Vec.new _) no_hint_targets fun _ m mem p run => by
    obtain ⟨setOp, setItems⟩ := PlanAddresses.bound_settled run
    have all : ∀ c ∈ AllChecks p, Settled c.address := fun c m => (List.mem_append.mp m).elim (setOp c) fun m => by
      obtain ⟨it, mi, m⟩ := List.mem_flatMap.mp m; exact setItems it mi c m
    rw [settled_width all]
    have ⟨⟨_, _, _, _, _, desc⟩, live⟩ := known
    obtain ⟨paths, named⟩ := catalog_method_inputs desc m mem
    refine Nat.lt_of_le_of_lt ?_ (plan_count (call := call) (p := p) known mem no_hint_targets ?_)
    · rw [List.length_append]; exact Nat.le_add_right ..
    exact read_of_run (bind_full_exact (SchemaRules.catalog_facts desc).2.2.2 live m mem call Hintless.Hintless no_hint_targets paths named JsonBody
      (fun _ => json_exact s.catalog.schema m call.body) (fun _ _ reads => json_sound reads)) run
  exact ⟨out, run, hintless_offer known law⟩

/-! ## An offer is what the server would decide -/

section
variable {world : World} {s : client.Advice} {m : descriptor.Method} {p : request.Plan} {ceiling : policy.Ceiling}
  (honest : ∀ fr ∈ s.history.val, Honest world fr) (coherent : Coherent world) (one : OneCaller s.history.val)
include honest

/-- One live snapshot's rules allow all of these checks, the ceiling admits them, and none is left to the server. -/
def Permitted (world : World) (s : client.Advice) (m : descriptor.Method) (ceiling : policy.Ceiling) (cs : List request.Check) : Prop :=
  (∀ c ∈ cs, Selectors.Permits ceiling c.permission ∧ Direct m c ∧ Patterned s.catalog c) ∧
    ∃ t, Proves world s.history.val s.now s.maximum t fun rules => ∀ c ∈ cs, Granted rules c

/-- A live snapshot's rules refuse one of these checks. -/
def Rejected (world : World) (s : client.Advice) (m : descriptor.Method) (cs : List request.Check) : Prop :=
  ∃ c ∈ cs, Direct m c ∧ ∃ t, Proves world s.history.val s.now s.maximum t (Refused · c)

include coherent one in
theorem whole_allow (h : Whole s m p ceiling .Allow) :
    p.invalid = false ∧ p.blank = none ∧ (∀ it ∈ p.items.val, ¬ Unnamed it) ∧ AllChecks p ≠ [] ∧ Permitted world s m ceiling (AllChecks p) := by
  rcases h with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨proper, w, law, eq⟩⟩
  · cases bad
  · cases bad
  split at eq
  · cases eq
  · rename_i filled
    subst eq
    obtain ⟨within, some_, proved⟩ := allow_true honest coherent one law
    refine ⟨?_, Classical.byContradiction fun h => filled ⟨h, rfl⟩, fun it m u => proper (.inr (.inl ⟨it, m, u⟩)), some_, within, proved⟩
    cases i : p.invalid
    · rfl
    · exact (proper (.inl i)).elim

theorem whole_deny (h : Whole s m p ceiling .DenyPolicy) : Rejected world s m (AllChecks p) := by
  rcases h with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, w, law, eq⟩⟩
  · cases bad
  · cases bad
  split at eq
  · cases eq
  · subst eq; exact deny_true honest law

omit honest in
/-- What the snapshots say never speaks of the credential's ceiling. -/
theorem finds_rules {now c fs f} (h : Finds s m now c (some fs)) (mf : f ∈ fs) : f.1 ≠ .DenyCeiling := by
  intro e
  unfold Finds at h
  cases a : c.address <;> rw [a] at h <;> dsimp only at h
  · cases h
  · obtain ⟨⟨v, tok⟩, law, eq⟩ := h; cases eq
    cases List.mem_singleton.mp mf
    dsimp only at e; subst e
    obtain ⟨_, w, _, _, ⟨_, law⟩ | ⟨_, bad⟩⟩ := law
    · cases w with
      | none => cases law
      | some t => rcases law.2 with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, bad⟩⟩⟩⟩ <;> cases bad
    · cases bad
  · rcases h with ⟨_, bad⟩ | ⟨_, ⟨v, tok⟩, law, eq⟩
    · cases bad
    cases eq; cases List.mem_singleton.mp mf
    dsimp only at e; subst e
    obtain ⟨_, _, w, _, _, _, _, _, ⟨_, bad⟩ | ⟨_, law⟩⟩ := law
    · cases bad
    · cases w with
      | none => cases law
      | some t => rcases law.2 with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, bad⟩⟩⟩ <;> cases bad
  · rcases h with ⟨_, bad⟩ | ⟨_, fs', ranged, eq⟩
    · cases bad
    cases eq
    obtain ⟨_, _, r, _, eq⟩ := ProjectionServer.behind ranged f mf
    rw [eq] at e; dsimp only at e; split at e <;> cases e
  · cases h; cases List.mem_singleton.mp mf; cases e

omit honest in
theorem evaluated_ceiling {cs now} (h : Evaluated s m cs ceiling now .DenyCeiling) : Beyond ceiling cs := by
  rcases h with ⟨beyond, _⟩ | ⟨_, ⟨_, bad⟩ | ⟨found, each, comb⟩⟩
  · exact beyond
  · cases bad
  rcases comb with ⟨_, bad⟩ | ⟨_, ⟨_, f, first, eq⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, bad⟩⟩⟩⟩⟩
  · cases bad
  · obtain ⟨fs, mfs, mf⟩ := List.mem_flatten.mp first.mem
    obtain ⟨c, _, law⟩ := ProjectionServer.behind each fs mfs
    exact (finds_rules law mf eq.symm).elim
  · cases bad
  · cases bad
  · cases bad
  · cases bad

omit honest in
theorem whole_ceiling (h : Whole s m p ceiling .DenyCeiling) : Beyond ceiling (AllChecks p ++ BlankChecks p) := by
  rcases h with ⟨beyond, _⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, w, law, eq⟩⟩
  · exact beyond
  · cases bad
  split at eq
  · cases eq
  · subst eq
    obtain ⟨c, mc, no⟩ := evaluated_ceiling law
    exact ⟨c, List.mem_append_left _ mc, no⟩

omit honest in
theorem single_ceiling {it} (h : Single s m p ceiling it .DenyCeiling) : Beyond ceiling (p.operation.val ++ it.checks.val) := by
  rcases h with ⟨beyond, _⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, law⟩⟩
  · exact beyond
  · cases bad
  · exact evaluated_ceiling law

include coherent one in
theorem single_allow {it} (h : Single s m p ceiling it .Allow) :
    p.invalid = false ∧ it.invalid = false ∧ ¬ Unnamed it ∧ it.checks.val ≠ [] ∧ Permitted world s m ceiling (p.operation.val ++ it.checks.val) := by
  rcases h with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨proper, law⟩⟩
  · cases bad
  · cases bad
  obtain ⟨within, _, proved⟩ := allow_true honest coherent one law
  refine ⟨?_, ?_, fun e => proper (.inr (.inr (.inl e))), fun e => proper (.inr (.inr (.inr e))), within, proved⟩
  · cases i : p.invalid
    · rfl
    · exact (proper (.inl i)).elim
  · cases i : it.invalid
    · rfl
    · exact (proper (.inr (.inl i))).elim

theorem single_deny {it} (h : Single s m p ceiling it .DenyPolicy) : Rejected world s m (p.operation.val ++ it.checks.val) := by
  rcases h with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, law⟩⟩
  · cases bad
  · cases bad
  · exact deny_true honest law
end

/-- The call is to this method, which declares its permissions. -/
def Called (cat : descriptor.Catalog) (call : request.Call) (m : descriptor.Method) : Prop :=
  Scan.Lookup (fun m => m.rpc = call.rpc) cat.methods.val (some m) ∧ m.disposition = .Requirements

/-- What an offer promises about the call the server would bind from the same bytes. -/
def KeptUnder (under : alias.Aliases) (world : World) (s : client.Advice) (call : request.Call) (ceiling : policy.Ceiling) : client.Offer → Prop
  | .Atomic v => (v = .Allow → ∃ m, Called s.catalog call m ∧ ∃ p, FullBodyUnder JsonBody s.catalog m call under (some p) ∧
        ¬ Apart m p ∧ p.invalid = false ∧ p.blank = none ∧ (∀ it ∈ p.items.val, ¬ Unnamed it) ∧ AllChecks p ≠ [] ∧ Permitted world s m ceiling (AllChecks p)) ∧
      (v = .DenyPolicy → ∃ m, Called s.catalog call m ∧ ∃ p, FullBodyUnder JsonBody s.catalog m call under (some p) ∧
        ¬ Apart m p ∧ Rejected world s m (AllChecks p)) ∧
      (v = .DenyCeiling → ∃ m, Called s.catalog call m ∧ ∃ p, FullBodyUnder JsonBody s.catalog m call under (some p) ∧
        ¬ Apart m p ∧ Beyond ceiling (AllChecks p ++ BlankChecks p))
  | .Partial _ vs => ∃ m, Called s.catalog call m ∧ ∃ p, FullBodyUnder JsonBody s.catalog m call under (some p) ∧ Apart m p ∧
      List.Forall₂ (fun it v => (v = .Allow → p.invalid = false ∧ it.invalid = false ∧ ¬ Unnamed it ∧ it.checks.val ≠ [] ∧
          Permitted world s m ceiling (p.operation.val ++ it.checks.val)) ∧
        (v = .DenyPolicy → Rejected world s m (p.operation.val ++ it.checks.val)) ∧
        (v = .DenyCeiling → Beyond ceiling (p.operation.val ++ it.checks.val))) p.items.val vs.val

/-- With no hints, the promise is about the call the server binds with no aliases. -/
abbrev Kept := KeptUnder Hintless.Plainly

theorem offered_kept {under : alias.Aliases} {world : World} {s : client.Advice} {call ceiling o} (honest : ∀ fr ∈ s.history.val, Honest world fr) (coherent : Coherent world)
    (one : OneCaller s.history.val) (h : OfferedUnder under s call ceiling (.Ok o)) : KeptUnder under world s call ceiling o := by
  have quiet : KeptUnder under world s call ceiling (.Atomic .Defer) := ⟨nofun, nofun, nofun⟩
  obtain ⟨found, first, h⟩ := h
  cases found with
  | none => rcases h with ⟨_, bad⟩ | ⟨_, e⟩ <;> cases ‹_ = _›; exact quiet
  | some m =>
  obtain ⟨w, _, h⟩ := h
  cases w with
  | some u => cases h
  | none =>
  simp only [Answered, Carried] at h
  cases d : m.disposition <;> simp only [d] at h
  case HandlerPolicy | Unimplemented | Undeclared => cases h; exact quiet
  rcases h with ⟨_, h⟩ | ⟨_, plan, bound, h⟩
  · cases h; exact quiet
  cases plan with
  | none => cases h; exact quiet
  | some p =>
  obtain ⟨o', planned, e⟩ := h
  cases e
  rcases planned with ⟨apart, v, opLaw, h⟩ | ⟨apart, v, whole, rfl⟩
  · rcases h with ⟨_, rfl⟩ | ⟨_, ⟨settled, vs, filled, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, vs, each, rfl⟩⟩⟩
    · exact quiet
    · refine ⟨m, ⟨first, d⟩, p, bound, apart, ?_⟩
      have notAllow : v ≠ .Allow := by rintro rfl; rcases settled with h | h <;> cases h
      have denied : v = .DenyPolicy → Rejected world s m p.operation.val := fun e => by
        subst e
        rcases opLaw with ⟨_, bad⟩ | ⟨_, law⟩
        · cases bad
        · exact deny_true honest law
      have capped : v = .DenyCeiling → Beyond ceiling p.operation.val := fun e => by
        subst e
        rcases opLaw with ⟨_, bad⟩ | ⟨_, law⟩
        · cases bad
        · exact evaluated_ceiling law
      rw [filled]
      have go : ∀ its : List request.Item, List.Forall₂ (fun it v => (v = client.Verdict.Allow → p.invalid = false ∧ it.invalid = false ∧ ¬ Unnamed it ∧ it.checks.val ≠ [] ∧
          Permitted world s m ceiling (p.operation.val ++ it.checks.val)) ∧
        (v = .DenyPolicy → Rejected world s m (p.operation.val ++ it.checks.val)) ∧
        (v = .DenyCeiling → Beyond ceiling (p.operation.val ++ it.checks.val))) its (List.replicate its.length v) := by
        intro its
        induction its with
        | nil => exact .nil
        | cons it its ih =>
          refine .cons ⟨fun e => (notAllow e).elim, fun e => ?_, fun e => ?_⟩ ih
          · obtain ⟨c, mc, direct, t, proof⟩ := denied e
            exact ⟨c, List.mem_append_left _ mc, direct, t, proof⟩
          · obtain ⟨c, mc, no⟩ := capped e
            exact ⟨c, List.mem_append_left _ mc, no⟩
      exact go _
    · exact quiet
    · refine ⟨m, ⟨first, d⟩, p, bound, apart, each.imp fun it v law => ⟨?_, ?_, ?_⟩⟩
      · rintro rfl; exact single_allow honest coherent one law
      · rintro rfl; exact single_deny honest law
      · rintro rfl; exact single_ceiling law
  · refine ⟨?_, ?_, ?_⟩
    · rintro rfl; exact ⟨m, ⟨first, d⟩, p, bound, apart, whole_allow honest coherent one whole⟩
    · rintro rfl; exact ⟨m, ⟨first, d⟩, p, bound, apart, whole_deny honest whole⟩
    · rintro rfl; exact ⟨m, ⟨first, d⟩, p, bound, apart, whole_ceiling whole⟩

#print axioms offered_kept
#print axioms offer_with_aliases
#print axioms offer
end AuthzProof.AdviceOffer
