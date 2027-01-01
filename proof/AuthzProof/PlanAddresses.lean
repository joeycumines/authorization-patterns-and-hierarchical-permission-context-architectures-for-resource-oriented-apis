module
public import AuthzProof.Hintless
public import AuthzProof.Triple
public import AuthzProof.PlanAddress

/-! §§3.4, 4.4. Every check of a bound plan takes its address from one place, the
    resolution of the name it supplied. What holds of every name with its resolved
    address, of the root and of an unbound name holds of the whole plan. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
set_option linter.unusedVariables false

namespace AuthzProof.PlanAddresses

/-- Whatever this run returns has this property. -/
def Post {α : Type} (x : Result α) (Q : α → Prop) : Prop := ∀ a, x = .ok a → Q a

theorem Post.ret {α : Type} {a : α} {Q : α → Prop} (h : Q a) : Post (.ok a) Q := by rintro _ ⟨⟩; exact h

theorem Post.bind {α β : Type} {x : Result α} {f : α → Result β} {P : α → Prop} {Q : β → Prop} (h : Post x P) (k : ∀ a, P a → Post (f a) Q) :
    Post (x >>= f) Q := by
  cases x with
  | ok a => exact k a (h a rfl)
  | fail e => exact nofun
  | exhausted => exact nofun

/-- Go past a step whose answer does not matter. -/
theorem Post.past {α β : Type} {x : Result α} {f : α → Result β} {Q : β → Prop} (k : ∀ a, Post (f a) Q) : Post (x >>= f) Q :=
  Post.bind (P := fun _ => True) (fun _ _ => trivial) fun a _ => k a

theorem Post.ite {α : Type} {c : Prop} [Decidable c] {x y : Result α} {Q : α → Prop} (a : c → Post x Q) (b : ¬ c → Post y Q) : Post (if c then x else y) Q := by
  split
  · exact a ‹_›
  · exact b ‹_›

/-- Branches that meet again: what they agree on is enough for the rest. -/
theorem Post.meet {α β : Type} {x : Result β} {Q : β → Prop} (jp : α → Result β) (P : α → Prop)
    (next : ∀ a, P a → Post (jp a) Q) (main : (∀ a, P a → Post (jp a) Q) → Post x Q) : Post x Q := main next

macro "joined " k:ident P:term:max : tactic =>
  `(tactic| (extract_lets -underBinder +onlyGivenNames $k:ident; refine Post.meet $k $P ?_ ?_))

theorem Post.go {α β : Type} {jp : α → Result β} {P : α → Prop} {Q : β → Prop} {a : α} (next : ∀ a, P a → Post (jp a) Q) (h : P a) :
    Post (Result.ok a >>= jp) Q := next a h

macro "tidy" : tactic => `(tactic| dsimp -zeta -zetaHave only)

/-- What a loop carries, and what it leaves. -/
def Step {α β : Type} (I : α → Prop) (Q : β → Prop) : ControlFlow α β → Prop
  | .cont a => I a
  | .done b => Q b

theorem Post.loop {α β : Type} [LoopBound α] {body : α → Result (ControlFlow α β)} {I : α → Prop} {Q : β → Prop}
    (step : ∀ a, I a → Post (body a) (Step I Q)) {a : α} (start : I a) : Post (Aeneas.Bounded.loop body a) Q := by
  unfold Aeneas.Bounded.loop
  generalize LoopBound.steps a = n
  induction n generalizing a with
  | zero => exact nofun
  | succ n ih =>
    have here := step a start
    simp only [iterate]
    rcases e : body a with (a' | b) | e' | _
    · exact ih (here _ e)
    · exact Post.ret (here _ e)
    · exact nofun
    · exact nofun

section
variable {G : Str → request.Address → Prop}

def Fine (G : Str → request.Address → Prop) (cs : Vec request.Check) : Prop := ∀ c ∈ cs.val, G c.supplied c.address
def Items (G : Str → request.Address → Prop) (its : Vec request.Item) : Prop := ∀ it ∈ its.val, Fine G it.checks

theorem fine_new : Fine G (Vec.new _) := fun _ m => by simp [Vec.new] at m
theorem items_new : Items G (Vec.new _) := fun _ m => by simp [Vec.new] at m

theorem push_fine {cs c} (h : Fine G cs) (one : G c.supplied c.address) : Post (alloc.vec.Vec.push cs c) (Fine G) := by
  intro out run
  have e := Vec.push_eq_ok_iff.mp run
  intro x m
  rw [e] at m
  rcases List.mem_append.mp m with m | m
  · exact h x m
  · cases List.mem_singleton.mp m; exact one

theorem push_items {its : Vec request.Item} {it} (h : Items G its) (one : Fine G it.checks) : Post (alloc.vec.Vec.push its it) (Items G) := by
  intro out run
  have e := Vec.push_eq_ok_iff.mp run
  intro x m
  rw [e] at m
  rcases List.mem_append.mp m with m | m
  · exact h x m
  · cases List.mem_singleton.mp m; exact one

theorem edit_item {its : Vec request.Item} (h : Items G its) (i : Std.Usize) :
    Post (Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Item) its i)
      fun s => Fine G s.1.checks ∧ ∀ it, Fine G it.checks → Items G (s.2 it) := by
  intro s run
  by_cases lt : i.val < its.val.length
  · obtain ⟨s', run', found, back⟩ := Triple.total (Triple.vec_index_mut_spec its i) lt
    cases run.symm.trans run'
    refine ⟨h _ (List.mem_of_getElem? found), fun it good x m => ?_⟩
    rw [back] at m
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact h x m
    · exact good
  · exfalso
    simp only [Vec.index_mut_usize_eq, Vec.deref_eq, Slice.index_mut_usize, Slice.lookup_eq, Slice.index_usize] at run
    have out : ¬ i.val < (Slice.len its).val := by simpa using lt
    rw [ite_eq_right out] at run
    cases run

/-! ## Where an address comes from -/

/-- Every address a name resolves to under these aliases, the root and an unbound name are `G`. -/
structure Source (G : Str → request.Address → Prop) (aliases : alias.Aliases) : Prop where
  unbound : ∀ s, G s .Unbound
  root : ∀ s n, name.Name.root = .ok n → G s (.Concrete n)
  made : ∀ b s n a, request.resolve_name b s aliases = .ok n → request.target_address b n.address = .ok a → G s a

variable {aliases : alias.Aliases} (src : Source G aliases)
include src

theorem bind_one (m b p s) : Post (request.bind_one m b p s aliases) (fun c => G c.supplied c.address) := by
  unfold request.bind_one
  refine Post.bind (P := fun n => request.resolve_name b s aliases = Result.ok n) (fun _ h => h) fun n hn => ?_
  refine Post.bind (P := fun a => request.target_address b n.address = Result.ok a) (fun _ h => h) fun a ha => ?_
  joined jp (fun _ => True)
  · refine fun _ _ => Post.past fun _ => Post.past fun _ => Post.past fun _ => Post.bind (P := (· = s)) (Post.ret rfl) fun t same => ?_
    subst same
    exact Post.ret (src.made _ _ _ _ hn ha)
  intro next; clear_value jp
  split
  · exact Post.go next trivial
  · exact Post.past fun _ => Post.past fun _ => Post.go next trivial

theorem collect_permission (m b p) : Post (request.collect_permission m b p aliases) (fun c => G c.supplied c.address) := by
  unfold request.collect_permission
  split
  · refine Post.past fun _ => Post.past fun _ => Post.past fun _ => Post.bind (P := fun n => name.Name.root = Result.ok n) (fun _ h => h) fun n hn => ?_
    exact Post.ret (src.root _ n hn)
  all_goals exact Post.past fun _ => bind_one src _ _ _ _

/-- A plan's operation checks beside its items'. -/
def Both (G : Str → request.Address → Prop) (s : Vec request.Check × Vec request.Item) : Prop := Fine G s.1 ∧ Items G s.2

omit src in
theorem ensure_item {its} (h : Items G its) (i) : Post (request.ensure_item its i) (Items G ·.2) := by
  unfold request.ensure_item request.ensure_item_loop
  refine Post.bind (P := Items G) (Post.loop (I := fun s => Items G s.1) ?_ h) fun _ h => Post.ret h
  rintro ⟨its, cur⟩ h
  tidy
  unfold request.ensure_item_loop.body
  refine Post.ite (fun _ => ?_) fun _ => Post.ret h
  exact Post.past fun _ => Post.bind (push_items h fine_new) fun _ h => Post.past fun _ => Post.ret h

omit src in
theorem push_writer_check {c op its} (w i) (one : G c.supplied c.address) (h : Both G (op, its)) : Post (request.push_writer_check w i c op its) (Both G) := by
  unfold request.push_writer_check
  refine Post.ite (fun _ => ?_) fun _ => Post.bind (push_fine h.1 one) fun _ f => Post.ret ⟨f, h.2⟩
  refine Post.bind (ensure_item h.2 i) fun ⟨_, its⟩ good => ?_
  refine Post.bind (edit_item good i) fun ⟨it, back⟩ ⟨a, b⟩ => ?_
  exact Post.bind (push_fine a one) fun _ f => Post.ret ⟨h.1, b _ f⟩

theorem apply_writer_guards {op its} (m w i u gs s) (h : Both G (op, its)) : Post (request.apply_writer_guards m w i u gs s op its aliases) (Both G) := by
  unfold request.apply_writer_guards request.apply_writer_guards_loop
  refine Post.loop (I := fun s => Both G (s.2.1, s.2.2.1) ∧ s.2.2.2.1 = aliases) ?_ ⟨h, rfl⟩
  rintro ⟨w, op, its, al, j⟩ ⟨h, same⟩
  change Both G (op, its) at h
  change al = aliases at same
  subst same
  tidy
  unfold request.apply_writer_guards_loop.body
  extract_lets -underBinder +onlyGivenNames n
  refine Post.ite (fun _ => ?_) fun _ => Post.ret h
  refine Post.past fun p => Post.bind (bind_one src _ _ _ _) fun c one => ?_
  refine Post.bind (push_writer_check w i one h) fun ⟨op, its⟩ h => ?_
  tidy
  joined jp (fun s => Both G (s.2.2.1, s.2.2.2.1) ∧ s.2.2.2.2 = al)
  · exact fun ⟨_, _, _, _, _⟩ h => Post.past fun _ => Post.ret h
  intro next; clear_value jp
  refine Post.ite (fun _ => ?_) fun _ => Post.go next ⟨h, rfl⟩
  joined jp (fun _ => True)
  rotate_left
  · intro next; clear_value jp
    split <;> exact Post.go next trivial
  refine fun ⟨w1, b1⟩ _ => ?_
  dsimp -zeta -zetaHave only [jp]
  joined jp (fun s => Both G (s.2.1, s.2.2.1) ∧ s.2.2.2 = al)
  · exact fun ⟨_, _, _, _⟩ h => Post.go next h
  intro next; clear_value jp
  refine Post.ite (fun _ => ?_) fun _ => Post.go next ⟨h, rfl⟩
  joined jp (fun s => Both G s.2)
  · exact fun ⟨_, _, _⟩ h => Post.go next ⟨h, rfl⟩
  intro next; clear_value jp
  split
  case h_2 =>
    refine Post.past fun _ => Post.past fun _ => Post.past fun _ => Post.bind (bind_one src _ _ _ _) fun c one => ?_
    exact Post.bind (push_writer_check _ i one h) fun ⟨_, _⟩ h => Post.go next h
  all_goals exact Post.go next h

theorem apply_writer_names {op its} (m w i u gs ns) (h : Both G (op, its)) : Post (request.apply_writer_names m w i u gs ns op its aliases) (Both G) := by
  unfold request.apply_writer_names request.apply_writer_names_loop
  refine Post.past fun it => Post.loop (I := fun s => Both G s.2) ?_ h
  rintro ⟨it, op, its⟩ h
  dsimp -zeta -zetaHave only at h ⊢
  unfold request.apply_writer_names_loop.body
  refine Post.past fun ⟨o, it⟩ => ?_
  cases o with
  | none => exact Post.ret h
  | some s => exact Post.bind (apply_writer_guards src m w i u gs s h) fun ⟨_, _⟩ h => Post.ret h

omit src in
theorem report_update {cs} (d) (h : Fine G cs) : Post (request.report_update d cs) (Fine G) := by
  unfold request.report_update
  refine Post.past fun _ => Post.ite (fun _ => ?_) fun _ => Post.ret h
  unfold request.report_update_loop
  refine Post.past fun key => Post.loop (I := fun s => Fine G s.1) ?_ h
  rintro ⟨cs, i⟩ h
  dsimp -zeta -zetaHave only at h ⊢
  unfold request.report_update_loop.body
  refine Post.ite (fun lt => ?_) fun _ => Post.ret h
  obtain ⟨⟨c, back⟩, run, found, put⟩ := Triple.total (Triple.vec_index_mut_spec cs i) (cs.len_val ▸ (show i.val < cs.len.val from lt))
  refine Post.past fun _ => ?_
  rw [run, bind_ok]
  refine Post.past fun _ => Post.ret fun x m => ?_
  dsimp only at m
  rw [put] at m
  rcases List.mem_or_eq_of_mem_set m with m | rfl
  · exact h x m
  · exact h c (List.mem_of_getElem? found)

theorem apply_writer_step {op its} (m d mask i sel) (h : Both G (op, its)) :
    Post (request.apply_writer_step m d mask i op its sel aliases) fun s => Both G (s.2.1, s.2.2.1) := by
  unfold request.apply_writer_step
  split
  · exact Post.ret h
  refine Post.past fun _ => Post.past fun _ => Post.ite (fun _ => ?_) fun _ => ?_
  all_goals
    refine Post.past fun _ => ?_
    split
    all_goals
      refine Post.past fun _ => Post.past fun _ => Post.bind (apply_writer_names src _ _ _ _ _ _ h) fun ⟨op, its⟩ h => ?_
      tidy
      refine Post.ite (fun _ => Post.past fun _ => Post.ite (fun _ => ?_) fun _ => Post.ret h) fun _ => Post.ret h
      first
      | exact Post.bind (report_update _ h.1) fun _ f => Post.ret ⟨f, h.2⟩
      | refine Post.bind (ensure_item h.2 i) fun ⟨_, its⟩ good => ?_
        refine Post.bind (edit_item good i) fun ⟨it, back⟩ ⟨a, b⟩ => ?_
        exact Post.bind (report_update _ a) fun _ f => Post.ret ⟨h.1, b _ f⟩

theorem apply_writer {op its} (m d mask sel) (h : Both G (op, its)) :
    Post (request.apply_writer m d mask op its sel aliases) fun s => Both G (s.2.1, s.2.2.1) := by
  unfold request.apply_writer
  split
  · exact Post.ret h
  unfold request.apply_writer_loop
  refine Post.past fun _ => Post.past fun _ => Post.loop (I := fun s => Both G (s.1, s.2.1)) ?_ h
  rintro ⟨op, its, sel, bad, i⟩ h
  dsimp -zeta -zetaHave only at h ⊢
  unfold request.apply_writer_loop.body
  refine Post.ite (fun _ => ?_) fun _ => Post.ret h
  refine Post.bind (apply_writer_step src _ _ _ _ _ (h : Both G (_, _))) fun ⟨_, op, its, _⟩ h => ?_
  dsimp -zeta -zetaHave only at h ⊢
  joined jp (fun s => Both G (s.1, s.2.1))
  · exact fun ⟨_, _, _, _⟩ h => Post.past fun _ => Post.ret h
  intro next; clear_value jp
  refine Post.ite (fun _ => ?_) fun _ => Post.go next h
  joined jp (fun s => Items G s.1)
  · exact fun ⟨_, _⟩ f => Post.go next ⟨h.1, f⟩
  intro next; clear_value jp
  refine Post.ite (fun _ => ?_) fun _ => Post.go next h.2
  refine Post.bind (ensure_item h.2 i) fun ⟨_, its⟩ good => ?_
  exact Post.bind (edit_item good i) fun ⟨it, back⟩ ⟨a, b⟩ => Post.go next (b _ a)

omit src in
theorem name_item {its} (h : Items G its) (i a) (hidden : Bool) : Post (request.name_item its i a hidden) (Items G) := by
  unfold request.name_item
  refine Post.bind (ensure_item h i) fun ⟨_, its⟩ good => ?_
  refine Post.bind (edit_item good i) fun ⟨it, back⟩ ⟨a, b⟩ => ?_
  dsimp only at a b ⊢
  exact Post.bind (edit_item (b { it with address := some _ } a) i) fun ⟨it, back⟩ ⟨a, b⟩ => Post.ret (b _ a)

omit src in
theorem bind_item_addresses {its} (m d) (h : Items G its) : Post (request.bind_item_addresses m d its aliases) (Items G) := by
  unfold request.bind_item_addresses
  split
  · exact Post.ret h
  refine Post.ite (fun _ => Post.past fun _ => Post.ite (fun _ => Post.ret h) fun _ => Post.past fun _ => ?_) fun _ => Post.ret h
  unfold request.name_items request.name_items_loop
  refine Post.past fun _ => Post.loop (I := fun s => Items G s.1) ?_ h
  rintro ⟨its, i⟩ h
  dsimp -zeta -zetaHave only at h ⊢
  unfold request.name_items_loop.body
  refine Post.ite (fun _ => ?_) fun _ => Post.ret h
  exact Post.past fun ⟨_, _⟩ => Post.bind (name_item h _ _ _) fun _ h => Post.past fun _ => Post.ret h

theorem bind_item_checks {its} (m d r c i) (h : Items G its) : Post (request.bind_item_checks m d r c i its aliases) (Items G) := by
  unfold request.bind_item_checks
  refine Post.past fun o => ?_
  cases o with
  | none =>
    refine Post.bind (edit_item h i) fun ⟨it, back⟩ ⟨a, b⟩ => ?_
    exact Post.bind (collect_permission src _ _ _) fun c one => Post.bind (push_fine a one) fun _ f => Post.ret (b _ f)
  | some path =>
    unfold request.bind_item_checks_loop
    refine Post.past fun _ => Post.past fun it => Post.loop (I := fun s => Items G s.2) ?_ h
    rintro ⟨it, its⟩ h
    dsimp -zeta -zetaHave only at h ⊢
    unfold request.bind_item_checks_loop.body
    refine Post.past fun ⟨o, it⟩ => ?_
    cases o with
    | none => exact Post.ret h
    | some s =>
      refine Post.bind (edit_item h i) fun ⟨it, back⟩ ⟨a, b⟩ => ?_
      exact Post.bind (bind_one src _ _ _ _) fun c one => Post.bind (push_fine a one) fun _ f => Post.ret (b _ f)

theorem collect_requirement {op its} (m d r) (h : Both G (op, its)) : Post (request.collect_requirement m d r op its aliases) (Both G) := by
  unfold request.collect_requirement
  refine Post.ite (fun _ => ?_) fun _ => ?_
  · refine Post.past fun _ => Post.past fun _ => Post.ite (fun _ => ?_) fun _ => ?_
    · refine Post.past fun _ => Post.ite (fun _ => ?_) fun _ => Post.ret h
      refine Post.past fun _ => Post.past fun _ => Post.past fun _ => Post.past fun _ => ?_
      exact Post.bind (push_fine h.1 (src.unbound _)) fun _ f => Post.ret ⟨f, h.2⟩
    · unfold request.collect_requirement_loop
      refine Post.bind (P := Items G) (Post.loop (I := fun s => Items G s.1) ?_ h.2) fun _ f => Post.ret ⟨h.1, f⟩
      rintro ⟨its, i⟩ h
      dsimp -zeta -zetaHave only at h ⊢
      unfold request.collect_requirement_loop.body
      refine Post.ite (fun _ => ?_) fun _ => Post.ret h
      refine Post.bind (ensure_item h i) fun ⟨_, its⟩ h => Post.past fun _ => ?_
      joined jp (Items G)
      · exact fun _ h => Post.past fun _ => Post.ret h
      intro next; clear_value jp
      exact Post.ite (fun _ => Post.bind (bind_item_checks src _ _ _ _ _ h) next) fun _ => Post.go next h
  · refine Post.past fun _ => Post.ite (fun _ => ?_) fun _ => Post.ret h
    exact Post.bind (collect_permission src _ _ _) fun _ one => Post.bind (push_fine h.1 one) fun _ f => Post.ret ⟨f, h.2⟩

omit src in
theorem reserve_items {its} (m d) (h : Items G its) : Post (request.reserve_items m d its) (Items G) := by
  unfold request.reserve_items
  split
  · exact Post.ret h
  refine Post.past fun _ => Post.ite (fun _ => Post.past fun i => ?_) fun _ => Post.ret h
  exact Post.bind (ensure_item h i) fun ⟨_, _⟩ h => Post.ret h

omit src in
theorem complete_items {its} (m d) (h : Items G its) : Post (request.complete_items m d its) (Items G) := by
  unfold request.complete_items
  refine Post.ite (fun _ => Post.ret h) fun _ => ?_
  unfold request.complete_items_loop
  refine Post.loop (I := fun s => Items G s.1) ?_ h
  rintro ⟨its, i⟩ h
  dsimp -zeta -zetaHave only at h ⊢
  unfold request.complete_items_loop.body
  refine Post.ite (fun _ => ?_) fun _ => Post.ret h
  joined jp (Items G)
  · exact fun _ h => Post.past fun _ => Post.ret h
  intro next; clear_value jp
  split
  · exact Post.go next h
  · refine Post.past fun id => Post.bind (edit_item h i) fun ⟨it, back⟩ ⟨a, b⟩ => Post.past fun _ => ?_
    exact Post.bind (edit_item (b {it with chosen_id := id} a) i) fun ⟨it, back⟩ ⟨a, b⟩ => Post.go next (b _ a)

omit src in
theorem finish_items {its} (s s1 d me v o o1 o2 b o3 m bad p q i) (h : Items G its) :
    Post (request.bind_message_with_aliases_loop1 s s1 d me v o o1 o2 b o3 m its bad p q i) (Items G ·.1) := by
  unfold request.bind_message_with_aliases_loop1
  refine Post.loop (I := fun s => Items G s.1) ?_ h
  rintro ⟨its, bad, i⟩ h
  dsimp -zeta -zetaHave only at h ⊢
  unfold request.bind_message_with_aliases_loop1.body
  refine Post.ite (fun _ => ?_) fun _ => Post.ret h
  refine Post.past fun _ => ?_
  joined jp (Items G)
  rotate_left
  · intro next; clear_value jp
    exact Post.ite (fun _ => Post.bind (edit_item h i) fun ⟨it, back⟩ ⟨a, b⟩ => Post.go next (b _ a)) fun _ => Post.go next h
  refine fun its h => ?_
  refine Post.past fun _ => ?_
  joined jp (fun _ => True)
  · exact fun _ _ => Post.past fun _ => Post.ret h
  intro next; clear_value jp
  exact Post.ite (fun _ => Post.ite (fun _ => Post.go next trivial) fun _ => Post.go next trivial) fun _ => Post.go next trivial

/-- Every check of the plan, on the whole call or on one item of it, has a `G` address. -/
def Placed (G : Str → request.Address → Prop) (p : request.Plan) : Prop := Fine G p.operation ∧ Items G p.items

omit src in
theorem check_chosen_ids {c ty plan} (h : Placed G plan) : Post (request.check_chosen_ids c ty plan) (Placed G) := by
  unfold request.check_chosen_ids request.check_chosen_ids_loop
  refine Post.bind (P := fun s => Both G (s.1, s.2.1)) (Post.loop (I := fun s => Placed G s.1) ?_ h) fun _ h => Post.ret (show Placed G _ from ⟨h.1, h.2⟩)
  rintro ⟨plan, i⟩ h
  dsimp -zeta -zetaHave only at h ⊢
  unfold request.check_chosen_ids_loop.body
  refine Post.ite (fun _ => ?_) fun _ => Post.ret h
  refine Post.past fun _ => Post.past fun _ => Post.past fun _ => ?_
  joined jp (fun s => Items G s.1)
  · exact fun ⟨_, _⟩ f => Post.past fun _ => Post.ret ⟨h.1, f⟩
  intro next; clear_value jp
  refine Post.ite (fun _ => Post.go next h.2) fun _ => ?_
  refine Post.bind (edit_item h.2 i) fun ⟨it, back⟩ ⟨a, b⟩ => ?_
  exact Post.ite (fun _ => Post.go next (b _ a)) fun _ => Post.go next (b _ a)

theorem bind_message (d m) : Post (request.bind_message_with_aliases d m aliases) (Placed G) := by
  unfold request.bind_message_with_aliases request.bind_message_with_aliases_loop0
  refine Post.bind (P := fun s => Both G s.2.2.2.2.2.2.2.2.2.2) (Post.loop (I := fun s => Both G (s.1, s.2.1)) ?_ ⟨fine_new, items_new⟩) ?_
  · rintro ⟨op, its, i⟩ h
    dsimp -zeta -zetaHave only at h ⊢
    unfold request.bind_message_with_aliases_loop0.body
    refine Post.ite (fun _ => ?_) fun _ => Post.ret h
    exact Post.past fun _ => Post.bind (collect_requirement src _ _ _ h) fun ⟨_, _⟩ h => Post.past fun _ => Post.ret h
  rintro ⟨s, s1, d, me, v, o, o1, o2, b, o3, op, its⟩ h
  dsimp -zeta -zetaHave only at h ⊢
  refine Post.past fun _ => Post.bind (apply_writer src _ _ _ _ h) fun ⟨_, op, its, _⟩ ⟨f, g⟩ => ?_
  dsimp -zeta -zetaHave only at f g ⊢
  refine Post.past fun _ => Post.past fun _ => ?_
  joined jp (Fine G)
  rotate_left
  · intro next; clear_value jp
    exact Post.ite (fun _ => Post.past fun _ => Post.ite (fun _ => Post.bind (report_update _ f) next) fun _ => Post.go next f) fun _ => Post.go next f
  refine fun op f => ?_
  refine Post.bind (reserve_items _ _ g) fun _ g => Post.bind (bind_item_addresses _ _ g) fun its g => Post.past fun _ => ?_
  joined jp (fun s => Items G s.1)
  rotate_left
  · intro next; clear_value jp
    refine Post.ite (fun _ => ?_) fun _ => Post.go next g
    refine Post.bind (P := fun s => Items G s.2) ?_ fun ⟨_, _⟩ g => Post.go next g
    intro s run
    unfold alloc.vec.Vec.pop at run
    cases run
    exact fun it m => g it (List.dropLast_subset _ (by simpa using m))
  refine fun ⟨its, _⟩ g => ?_
  dsimp -zeta -zetaHave only at g ⊢
  refine Post.past fun _ => Post.past fun _ => Post.bind (complete_items _ _ g) fun _ g => Post.bind (finish_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g) fun ⟨its, _⟩ g => ?_
  exact Post.past fun _ => Post.past fun _ => Post.past fun _ => Post.past fun _ => Post.past fun _ => Post.past fun _ => Post.ret ⟨f, g⟩

/-- **Every check a call binds to has an address the resolver gave.** -/
theorem bind_call (c d call) {plan} (run : request.bind_with_aliases c d call aliases = .ok (.Ok plan)) : Placed G plan := by
  have all : Post (request.bind_with_aliases c d call aliases) fun r => ∀ p, r = .Ok p → Placed G p := by
    unfold request.bind_with_aliases
    refine Post.past fun r => Post.past fun cf => ?_
    split
    · refine Post.bind (bind_message src _ _) fun plan h => ?_
      split
      · exact Post.ret fun _ e => by cases e; exact h
      · refine Post.past fun _ => Post.ite (fun _ => Post.past fun _ => Post.bind (check_chosen_ids h) fun _ h => Post.ret fun _ e => by cases e; exact h) fun _ => ?_
        refine Post.past fun _ => Post.ite (fun _ => ?_) fun _ => Post.ret fun _ e => by cases e; exact h
        refine Post.past fun _ => Post.past fun _ => Post.past fun _ => Post.past fun _ => ?_
        refine Post.ite (fun _ => ?_) fun _ => ?_ <;> exact Post.ret fun _ e => by cases e; exact h
    · rename_i residual
      intro r run p e
      subst e
      rcases residual with ⟨⟨⟩⟩ | e
      cases run
  exact all _ run _ rfl

end

/-! ## A call with no hints -/

/-- No name was left to a range of candidates. -/
def Settled (a : request.Address) : Prop := ∀ ps, a ≠ .Missing ps

theorem locate_settled (b s) : Post (request.locate b s) Settled := by
  have walk {β} [LoopBound β] {body : β → Result (ControlFlow β request.Address)} (h : ∀ s, Post (body s) (Step (fun _ => True) Settled)) (s : β) :
      Post (loop body s) Settled := Post.loop (I := fun _ => True) (fun s _ => h s) trivial
  unfold request.locate
  refine Post.past fun _ => Post.ite (fun _ => Post.ret nofun) fun _ => Post.past fun _ => Post.ite (fun _ => ?_) fun _ => Post.past fun _ => Post.past fun r => ?_
  · joined jp (fun _ => True)
    rotate_left
    · intro next; clear_value jp
      split <;> exact Post.go next trivial
    refine fun _ _ => Post.ite (fun _ => ?_) fun _ => Post.ret nofun
    unfold request.root_parent request.root_parent_loop
    refine Post.past fun _ => walk (fun it => ?_) _
    unfold request.root_parent_loop.body
    refine Post.past fun ⟨o, it⟩ => ?_
    cases o with
    | none => exact Post.ret nofun
    | some p => exact Post.past fun _ => Post.ite (fun _ => Post.past fun _ => Post.ret nofun) fun _ => Post.ret trivial
  · cases r with
    | Ok n =>
      unfold request.concrete request.concrete_loop
      refine Post.past fun _ => walk (fun it => ?_) _
      unfold request.concrete_loop.body
      refine Post.past fun ⟨o, it⟩ => ?_
      cases o with
      | none => exact Post.ret nofun
      | some p => exact Post.past fun _ => Post.ite (fun _ => Post.ret nofun) fun _ => Post.ret trivial
    | Err e =>
      unfold request.locate_loop
      refine Post.past fun _ => Post.past fun _ => walk (fun it => ?_) _
      unfold request.locate_loop.body
      refine Post.past fun ⟨o, it⟩ => ?_
      cases o with
      | none => exact Post.ret nofun
      | some p =>
        refine Post.past fun o => ?_
        cases o with
        | none => exact Post.ret trivial
        | some q => exact Post.ret nofun

theorem target_settled {b a} (h : Settled a) : Post (request.target_address b a) Settled := by
  unfold request.target_address
  split
  · exact Post.past fun _ => Post.ret nofun
  · exact Post.ret h
  · exact Post.ret h
  refine Post.past fun _ => ?_
  unfold request.parent_of_address
  split
  · exact Post.ret nofun
  · unfold request.parent_of_address_loop0
    refine Post.past fun _ => Post.past fun _ => Post.loop (I := fun _ => True) (fun it _ => ?_) trivial
    unfold request.parent_of_address_loop0.body
    refine Post.past fun ⟨o, it⟩ => ?_
    cases o with
    | none => exact Post.ret nofun
    | some p => exact Post.past fun _ => Post.ite (fun _ => Post.ret nofun) fun _ => Post.ret trivial
  · exact Post.past fun _ => Post.past fun _ => Post.ite (fun _ => Post.ret nofun) fun _ => Post.ret nofun
  · exact (h _ rfl).elim
  · exact Post.ret nofun

/-- With no hints, nothing is resolved to a range of candidates. -/
theorem hintless : Source (fun _ => Settled) Hintless.Hintless where
  unbound := fun _ => nofun
  root := fun _ _ _ => nofun
  made := fun b s n a rn ra => by
    refine target_settled ?_ a ra
    revert n
    have e : alias.Aliases.is_empty Hintless.Hintless = .ok true := by simp [alias.Aliases.is_empty, Primitives.slice_is_empty_exact]
    suffices Post (request.resolve_name b s Hintless.Hintless) (Settled ·.address) from fun n rn _ => this n rn
    unfold request.resolve_name
    rw [e, bind_ok]
    exact Post.bind (locate_settled b s) fun _ h => Post.ret h

/-- **A call bound with no hints leaves no name to a range of candidates.** -/
theorem bound_settled {c d call plan} (run : request.bind_with_aliases c d call Hintless.Hintless = .ok (.Ok plan)) : Placed (fun _ => Settled) plan :=
  bind_call hintless c d call run

#print axioms bound_settled
end AuthzProof.PlanAddresses
