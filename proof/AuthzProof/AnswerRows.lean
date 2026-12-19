module
public import AuthzProof.AnswerDisclosure

/-! The rows a singular method asks for are those the contract asks for. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open core.slice.iter (Iter)
set_option linter.deprecated.syntax false
namespace AuthzProof.Answer
open Triple RequestTree Alternation
open Scan (First)
open CheckPreview Selectors Hierarchy Decision
attribute [local spec 1] RequestTree.any

/-- An exact law, as a rule for a step. -/
theorem lawful {α : Type} {f : Aeneas.Bounded.Result α} {Q : α → Prop} (h : ∃ b, f = .ok b ∧ Q b) : ⦃⌜True⌝⦄ f ⦃⇓? b => ⌜Q b⌝⦄ :=
  partial_iff.mpr fun _ _ e => by obtain ⟨b, h, q⟩ := h; cases h.symm.trans e; exact q

theorem contains_spec (v : Slice name.Text) (n) : ⦃⌜True⌝⦄ server.contains v n ⦃⇓? b => ⌜b = true ↔ n ∈ v.val⌝⦄ :=
  lawful (by simpa using ServerHelpers.contains_exact v n)

theorem Short.unique {rpc t t'} (h : Short rpc t) (h' : Short rpc t') : t = t' := by
  obtain ⟨b, u, e, cut, no, yes, bad⟩ := h
  obtain ⟨b', u', e', cut', no', yes', bad'⟩ := h'
  have shorter : ∀ {a x a' x' : List Std.U8}, a ++ x = a' ++ x' → (a' = [] ∨ ∃ i, a' = i ++ [Slash]) → Slash ∉ x →
      a'.length ≤ a.length := by
    intro a x a' x' e cut no
    rcases cut with rfl | ⟨i, rfl⟩
    · simp
    · refine Classical.byContradiction fun h => no ?_
      have l : a.length ≤ i.length := by simp at h; omega
      have at' := congrArg (·[i.length]?) e
      simp only [List.getElem?_append_right l, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)] at at'
      exact List.mem_of_getElem? (by simpa using at')
  have len := Nat.le_antisymm (shorter (e'.symm.trans e) cut no') (shorter (e.symm.trans e') cut' no)
  obtain ⟨rfl, rfl⟩ := List.append_inj (e.symm.trans e') len
  apply Slice.val_inj
  by_cases v : Utf8Valid u
  · rw [yes v, yes' v]
  · rw [bad v, bad' v]

theorem parse_spec (s : Slice Std.U8) : ⦃⌜True⌝⦄ name.Text.parse s
    ⦃⇓? r => ⌜match r with | .Ok t => Utf8Valid s.val ∧ t.val = s.val | .Err _ => ¬ Utf8Valid s.val⌝⦄ := by
  refine partial_iff.mpr fun _ r e => ?_
  have same := of_ok (text_parsed s) trivial e
  obtain ⟨b, eb, ib⟩ := utf8Test s
  cases b with
  | true => cases same (ib.mp rfl); exact ⟨ib.mp rfl, rfl⟩
  | false =>
    unfold name.Text.parse at e
    rw [eb, bind_ok] at e
    cases e; exact fun h => Bool.false_ne_true (ib.mpr h)

section
attribute [local spec high] parse_spec

theorem short_spec (rpc) : ⦃⌜True⌝⦄ server.rpc_short rpc ⦃⇓? t => ⌜Short rpc t⌝⦄ := by
  have cut := loop_partial (body := fun (x : Std.Usize × Std.Usize) => server.rpc_short_loop0.body rpc x.1 x.2)
    (fun x => x.2.val ≤ x.1.val ∧ x.1.val ≤ rpc.val.length ∧ (x.2.val = 0 ∨ ∃ j, x.2.val = j + 1 ∧ rpc.val[j]? = some Slash) ∧
      ∀ j, x.2.val ≤ j → j < x.1.val → rpc.val[j]? ≠ some Slash)
    (fun s => s.val ≤ rpc.val.length ∧ (s.val = 0 ∨ ∃ j, s.val = j + 1 ∧ rpc.val[j]? = some Slash) ∧
      ∀ j, s.val ≤ j → j < rpc.val.length → rpc.val[j]? ≠ some Slash)
    (by
      rintro ⟨i, s⟩ ⟨a, b, d, e⟩
      dsimp only at a b d e ⊢
      unfold server.rpc_short_loop0.body
      returned
      all_goals grind [Slice.len, Slash])
  have copy : ∀ start : Std.Usize, ⦃⌜True⌝⦄ loop (fun (x : Std.Usize × alloc.vec.Vec Std.U8) =>
      server.rpc_short_loop1.body rpc x.1 x.2) (start, alloc.vec.Vec.new Std.U8)
      ⦃⇓? v => ⌜start.val ≤ rpc.val.length → v.val = rpc.val.drop start.val⌝⦄ := fun start =>
    partial_iff.mpr fun _ _ run le => by
      refine of_ok (loop_partial (fun x => start.val ≤ x.1.val ∧ x.1.val ≤ rpc.val.length ∧ x.2.val = (rpc.val.take x.1.val).drop start.val) (fun v => v.val = rpc.val.drop start.val) ?_ _ ?_) trivial run
      · rintro ⟨i, v⟩ ⟨low, high, copied⟩
        dsimp only at low high copied ⊢
        unfold server.rpc_short_loop1.body
        returned
        · have next := ‹rpc.val[_]? = some _›
          have grown := ‹_ = v.val ++ [_]›
          have step := ‹_ = i.val + 1›
          have more := (List.getElem?_eq_some_iff.mp next).1
          refine ⟨by omega, by omega, ?_⟩
          rw [grown, copied, step, List.take_add_one, next, Option.toList_some, List.drop_append_of_le_length (by
            rw [List.length_take]; omega)]
        · have stop : ¬ i.val < rpc.val.length := ‹¬ i < _›
          rw [copied, List.take_of_length_le (by omega)]
      · exact ⟨Nat.le_refl _, le, by simp [alloc.vec.Vec.new]⟩
  unfold server.rpc_short server.rpc_short_loop0 server.rpc_short_loop1
  have cut := cut ((⟨0, by decide⟩ : Std.Usize), (⟨0, by decide⟩ : Std.Usize)) ⟨Nat.le_refl _, Nat.zero_le _, .inl rfl, fun j _ h => absurd h (Nat.not_lt_zero j)⟩
  have split : ∀ {s : Nat} {t : name.Text}, (s ≤ rpc.val.length ∧ (s = 0 ∨ ∃ j, s = j + 1 ∧ rpc.val[j]? = some Slash) ∧
      ∀ j, s ≤ j → j < rpc.val.length → rpc.val[j]? ≠ some Slash) → (Utf8Valid (rpc.val.drop s) → t.val = rpc.val.drop s) →
      (¬ Utf8Valid (rpc.val.drop s) → t.val = []) → Short rpc t := by
    rintro s t ⟨le, start, quiet⟩ yes no
    refine ⟨rpc.val.take s, rpc.val.drop s, (List.take_append_drop _ _).symm, ?_, fun h => ?_, yes, no⟩
    · rcases start with rfl | ⟨j, rfl, slash⟩
      · exact .inl rfl
      · exact .inr ⟨rpc.val.take j, by rw [List.take_add_one, slash]; rfl⟩
    · obtain ⟨j, l, e⟩ := List.mem_iff_getElem.mp h
      rw [List.length_drop] at l
      rw [List.getElem_drop] at e
      exact quiet (s + j) (Nat.le_add_right _ _) (by omega) (by rw [← e]; exact List.getElem?_eq_getElem _)
  returned [cut, copy]
  all_goals
    rename (_ ≤ rpc.val.length) ∧ _ => found
    rename _ → _ = _ => tail
    replace tail := tail found.1
    refine split found.1 found.2.1 found.2.2 ?_ ?_ <;> first | exact fun _ => rfl | (simp_all; done)
end

theorem same_target_spec (a b) : ⦃⌜True⌝⦄ server.same_target a b
    ⦃⇓? r => ⌜r = true ↔ ServerHelpers.SameRequestTarget a b⌝⦄ := lawful (ServerHelpers.same_target_exact a b)

theorem text_eq_spec (a b : name.Text) : ⦃⌜True⌝⦄ name.Text.Insts.CoreCmpPartialEqText.eq a b
    ⦃⇓? r => ⌜r = true ↔ a = b⌝⦄ := partial_iff.mpr fun _ _ e => by
  cases (textEquality a b).symm.trans e; simp

theorem covers_spec (a b : name.Name) : ⦃⌜True⌝⦄ name.Name.covers a b ⦃⇓? r => ⌜r = true ↔ AuthzProof.Covers a b⌝⦄ :=
  lawful (ruleLaws.covers a b)

theorem selects_any_spec (r : policy.Rule) (ks : Slice name.Text) : ⦃⌜True⌝⦄ server.rule_selects_any r ks
    ⦃⇓? b => ⌜b = true ↔ ∃ key ∈ ks.val, key ∈ r.keys.val⌝⦄ := lawful (ServerScans.rule_selects_any_exact r ks)

attribute [local spec high] contains_spec same_target_spec text_eq_spec covers_spec selects_any_spec standard_eq_spec
  methods_spec

/-! ## What the method does -/

section
variable (k : Case)

theorem kind_spec : ⦃⌜True⌝⦄ server.read_kind k.method ⦃⇓? r => ⌜r = k.kind⌝⦄ := by
  have del := lawful (ServerScans.has_delete_requirement_exact k.method.requirements.deref)
  have wri := lawful (ServerScans.has_write_requirement_exact k.method.requirements.deref)
  unfold server.read_kind server.custom_read_kind server.read_kind_for
  returned [del, wri]
  all_goals simp_all [Case.kind]

theorem pending_kind_spec : ⦃⌜True⌝⦄ server.pending_kind k.method
    ⦃⇓? r => ⌜r = if k.method.server_streaming = true then .OpenStream else k.kind⌝⦄ := by
  have kind := kind_spec k
  unfold server.pending_kind
  returned [kind] <;> simp_all

theorem kind_eq_spec (a b : server.ReadKind) : ⦃⌜True⌝⦄ server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq a b
    ⦃⇓? r => ⌜r = true ↔ a = b⌝⦄ :=
  partial_iff.mpr fun _ _ e => by cases a <;> cases b <;> cases e <;> simp [server.ReadKind.read_discriminant]

theorem serves_spec (v : alloc.vec.Vec name.Text) : ⦃⌜True⌝⦄ server.contains_rpc k.method v.deref
    ⦃⇓? b => ⌜b = true ↔ k.Serves v⌝⦄ := by
  unfold server.contains_rpc Case.Serves
  returned [contains_spec, short_spec]
  · exact iff_of_true (by trivial) (.inl (‹_ ↔ k.method.rpc ∈ _›.mp ‹_›))
  · rename_i no full t short b
    refine fun h => h.trans ⟨fun m => .inr ⟨t, short, m⟩, ?_⟩
    rintro (m | ⟨t', short', m⟩)
    · exact (no (full.mpr m)).elim
    · exact short'.unique short ▸ m

theorem filter_spec (os : alloc.vec.Vec server.Obligation) : ⦃⌜True⌝⦄ server.maybe_push_item_filter os k.method.item_filter
    ⦃⇓? r => ⌜r.val = os.val ++ k.filter⌝⦄ := by
  unfold server.maybe_push_item_filter
  returned <;> simp_all [Case.filter]

theorem complete_spec (os : alloc.vec.Vec server.Obligation) (e) : ⦃⌜True⌝⦄ server.complete os e
    ⦃⇓? p => ⌜Case.Does os.val e (.Ok p)⌝⦄ := by
  have one := lawful (Q := fun o => o.effects.val = [e] ∧ o.failed_requests.val = [])
    ⟨_, ServerHelpers.outcome_one_exact e, rfl, rfl⟩
  unfold server.complete
  returned [one]
  exact ⟨_, _, rfl, rfl, rfl, ‹_ ∧ _›⟩

def Ranged (c : request.Check) : Prop := ∃ p, c.address = .Wildcard p

theorem first_range_spec (cs : Slice request.Check) : ⦃⌜True⌝⦄ server.first_range cs
    ⦃⇓? o => ⌜match o with
      | some p => ∃ c, First Ranged cs.val c ∧ c.address = .Wildcard p
      | none => ∀ c ∈ cs.val, ¬ Ranged c⌝⦄ := by
  have walk := seek Ranged (last := (· = none)) (hit := fun c o => ∃ p, o = some p ∧ c.address = .Wildcard p)
    (body := fun it => server.first_range_loop.body it)
    (by
      intro it
      unfold server.first_range_loop.body
      returned [pattern_clone_spec]
      all_goals first
        | exact .inl ⟨Next.last ‹_› ‹_›, rfl⟩
        | exact .inr ⟨_, _, Next.more ‹_› ‹_›, ⟨_, ‹_›⟩, _, rfl, ‹_›⟩
        | exact ⟨_, Next.more ‹_› ‹_›, by simp_all [Ranged]⟩)
  unfold server.first_range server.first_range_loop
  returned [walk]
  grind

/-! ## The other open checks -/

theorem shared_spec (plan : request.Plan) (chosen : Std.Usize) : ⦃⌜True⌝⦄
    server.all_pending_share_target k.method plan chosen k.rules k.errors
    ⦃⇓? b => ⌜∀ c, plan.operation.val[chosen.val]? = some c →
      (b = true ↔ ∀ d ∈ plan.operation.val, k.Open d → ServerHelpers.SameRequestTarget c.address d.address)⌝⦄ := by
  have view := view_spec k
  have walk := fun reference => seek_all (fun d => k.Open d → ServerHelpers.SameRequestTarget reference d.address)
    (last := (· = true))
    (body := fun it => server.all_pending_share_target_loop.body k.method k.rules k.errors reference it)
    (by
      intro it
      unfold server.all_pending_share_target_loop.body
      returned [view]
      all_goals clear view
      all_goals first
        | exact .inl ⟨Next.last ‹_› ‹_›, rfl⟩
        | (refine .inr ⟨_, _, Next.more ‹_› ‹_›, ?_, rfl⟩; simp_all [Case.Open]; done)
        | (refine ⟨_, Next.more ‹_› ‹_›, ?_⟩; simp_all [Case.Open]; done))
  unfold server.all_pending_share_target server.all_pending_share_target_loop
  returned [walk]
  all_goals grind

/-- One more element of a list, seen past a position. -/
theorem later {xs : List α} {i j : Nat} {x} (p : α → Bool) (h : xs[i]? = some x) :
    ((xs.take (i + 1)).drop (j + 1)).filter p =
      ((xs.take i).drop (j + 1)).filter p ++ if j < i ∧ p x = true then [x] else [] := by
  have len := (List.getElem?_eq_some_iff.mp h).1
  rw [take_more h, List.drop_append, List.filter_append]
  congr 1
  have l : (xs.take i).length = i := List.length_take_of_le (Nat.le_of_lt len)
  rw [l]
  by_cases a : j < i
  · simp [Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt a), a, List.filter_cons]
  · rw [List.drop_eq_nil_of_le (by simp; omega)]; simp [a]

theorem either {P Q : α → Prop} {xs : List α} (h : ∀ x ∈ xs, P x → Q x) {x} (m : x ∈ xs) : (P x ∧ Q x) ∨ ¬ P x :=
  (Classical.em (P x)).imp_left fun p => ⟨p, h x m p⟩

theorem beside {before rest : List α} {c x} {i : Nat} (h : (before ++ c :: rest)[i]? = some x) (far : i ≠ before.length) :
    (i < before.length ∧ x ∈ before) ∨ (before.length < i ∧ x ∈ rest) := by
  rcases Nat.lt_or_gt_of_ne far with l | l
  · rw [List.getElem?_append_left l] at h; exact .inl ⟨l, List.mem_of_getElem? h⟩
  · rw [List.getElem?_append_right (by omega), List.getElem?_cons, if_neg (by omega)] at h
    exact .inr ⟨l, List.mem_of_getElem? h⟩

open scoped Classical in
/-- The keys of the open checks after the chosen one, when they all ask for its row. -/
theorem extra_spec (plan : request.Plan) (chosen : Std.Usize) : ⦃⌜True⌝⦄
    server.extra_pending_keys k.method plan chosen k.rules k.errors
    ⦃⇓? v => ⌜∀ before c rest, plan.operation.val = before ++ c :: rest → before.length = chosen.val →
      (∀ d ∈ before, ¬ k.Open d) → (∀ d ∈ rest, k.Open d → ServerHelpers.SameRequestTarget c.address d.address) →
      v.val = (rest.filter fun d => decide (k.Open d)).map fun d => d.permission.key⌝⦄ := by
  have view := view_spec k
  refine partial_iff.mpr fun _ v run before c rest split at' quiet shared => ?_
  have walk := loop_partial
    (body := fun (x : alloc.vec.Vec name.Text × Std.Usize) =>
      server.extra_pending_keys_loop.body k.method plan.operation chosen k.rules k.errors c.address x.1 x.2)
    (fun x => x.1.val = (((plan.operation.val.take x.2.val).drop (chosen.val + 1)).filter
      fun d => decide (k.Open d)).map fun d => d.permission.key)
    (fun v => v.val = (rest.filter fun d => decide (k.Open d)).map fun d => d.permission.key)
    (by
      rintro ⟨keys, i⟩ ok
      dsimp only at ok ⊢
      unfold server.extra_pending_keys_loop.body
      returned [view]
      all_goals clear view
      case vc9.isFalse h =>
        rw [ok, take_all (Nat.le_of_not_lt h), split, ← at', List.drop_append, List.drop_eq_nil_of_le (Nat.le_succ _)]; simp
      case vc8.isTrue.isFalse.success =>
        have i_is : i.val = chosen.val := by simp_all
        have next := ‹UScalar.val _ = i.val + 1›
        rw [ok, List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]
      all_goals
        have far : i.val ≠ chosen.val := fun e => by
          have : i = chosen := UScalar.val_inj e
          simp_all
        have where' := beside (split ▸ ‹plan.operation.val[i.val]? = some _›) (at' ▸ far)
        rw [at'] at where'
        have next := ‹UScalar.val _ = i.val + 1›
        rw [next, later _ ‹plan.operation.val[i.val]? = some _›, List.map_append, ← ok]
        simp only [Case.Open] at quiet shared ⊢
        rcases where' with ⟨l, m⟩ | ⟨l, m⟩
        · have q := quiet _ m
          have l' := Nat.lt_asymm l
          first
          | (simp_all; done)
          | exact (q ((‹∀ q, k.View _ q ↔ _› policy.Preview.Pending).mpr rfl)).elim
        · rcases either shared m with ⟨o, s⟩ | o <;> simp_all)
  unfold server.extra_pending_keys server.extra_pending_keys_loop at run
  obtain ⟨c', hc, run⟩ := Follow.passed run
  have here := of_ok (index_any _ _) trivial hc
  rw [split, List.getElem?_append_right (by omega), at', Nat.sub_self] at here
  cases here
  exact of_ok (walk (_, _) (by simp [alloc.vec.Vec.new])) trivial run

/-! ## The facts a row must supply -/

theorem collect_spec (key : name.Text) (extra : Slice name.Text) : ⦃⌜True⌝⦄ server.collect_keys key extra
    ⦃⇓? v => ⌜∀ x, x ∈ v.val ↔ x ∈ key :: extra.val⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : Iter name.Text × alloc.vec.Vec name.Text) => server.collect_keys_loop.body x.1 x.2)
    (fun x => ∃ before, extra.val = before ++ x.1.remaining ∧ ∀ t, t ∈ x.2.val ↔ t = key ∨ t ∈ before)
    (fun v => ∀ t, t ∈ v.val ↔ t ∈ key :: extra.val)
    (by
      rintro ⟨it, keys⟩ ⟨before, all, ok⟩
      dsimp only at all ok ⊢
      unfold server.collect_keys_loop.body
      returned
      · have := Next.last ‹_› ‹_›; simp_all
      all_goals
        have step := Next.more ‹_› ‹_›
        refine ⟨before ++ [_], by rw [all, step]; exact (List.append_assoc _ [_] _).symm, fun t => ?_⟩
        grind)
  unfold server.collect_keys server.collect_keys_loop
  returned [walk]
  exact ⟨[], rfl, by simp_all⟩

abbrev fact (r : policy.Rule) : policy.Evaluation := ⟨r.source, r.scope, r.predicate, r.effect⟩

/-- What the rules seen so far, all of which bear on the row, ask of it. -/
structure Gathered (handled : List name.Text) (seen : List policy.Rule) (ps : List name.Text) (es : List policy.Evaluation) :
    Prop where
  known : ∀ r ∈ seen, ∀ p, r.predicate = some p → p ∈ handled
  predicates : ps = (seen.filterMap fun r => r.predicate).eraseDups
  evaluations : es = (seen.filter fun r => r.may_error).map fact

theorem Gathered.predicate {hs seen ps es} (g : Gathered hs seen ps es) {p} (p') (h : p ∈ hs)
    (e : p' = if p ∈ ps then ps else ps ++ [p]) {r : policy.Rule} (hr : r.predicate = some p) {es'}
    (hes : es' = if r.may_error = true then es ++ [fact r] else es) : Gathered hs (seen ++ [r]) p' es' := by
  obtain ⟨known, rfl, rfl⟩ := g
  refine ⟨fun x hx q hq => ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact known x hx q hq
    · cases List.mem_singleton.mp hx; cases hr.symm.trans hq; exact h
  · rw [e, List.filterMap_append, List.eraseDups_append]
    by_cases m : p ∈ seen.filterMap fun r => r.predicate
    · rw [if_pos (List.mem_eraseDups.mpr m)]
      have : [r].filterMap (fun r => r.predicate) = [p] := by simp [hr]
      rw [this, List.removeAll, List.filter_cons_of_neg (by simpa using m)]; simp
    · rw [if_neg (mt List.mem_eraseDups.mp m)]
      have : [r].filterMap (fun r => r.predicate) = [p] := by simp [hr]
      rw [this, List.removeAll, List.filter_cons_of_pos (by simpa using m)]; simp [List.eraseDups_cons]
  · rw [hes, List.filter_append, List.map_append]; by_cases m : r.may_error <;> simp [m]

theorem Gathered.plain {hs seen ps es} (g : Gathered hs seen ps es) {r : policy.Rule} (hr : r.predicate = none) {es'}
    (hes : es' = if r.may_error = true then es ++ [fact r] else es) : Gathered hs (seen ++ [r]) ps es' := by
  obtain ⟨known, rfl, rfl⟩ := g
  refine ⟨fun x hx q hq => ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact known x hx q hq
    · cases List.mem_singleton.mp hx; cases hr.symm.trans hq
  · rw [List.filterMap_append]; simp [hr]
  · rw [hes, List.filter_append, List.map_append]; by_cases m : r.may_error <;> simp [m]

theorem option_clone_spec (o : Option name.Text) : ⦃⌜True⌝⦄
    core.option.Option.clone name.Text.Insts.CoreCloneClone o ⦃⇓? r => ⌜r = o⌝⦄ := by
  unfold core.option.Option.clone
  returned <;> simp_all

theorem facts_spec (d : server.Read) (same : d.rules = k.rules) (clear : d.predicates.val = [] ∧ d.evaluations.val = []) :
    ⦃⌜True⌝⦄ server.Read.require_facts d k.srv.handlers
    ⦃⇓? x => ⌜let rules := k.bearing d.name (d.key :: d.extra_keys.val)
      (x.1 = true ↔ ¬ ∃ r ∈ rules, ∃ p, r.predicate = some p ∧ p ∉ k.srv.handlers.predicates.val) ∧
      ∃ ps es, x.2 = { d with predicates := ps, evaluations := es } ∧
        (x.1 = true → ps.val = (rules.filterMap fun r => r.predicate).eraseDups ∧
          es.val = (rules.filter fun r => r.may_error).map fact)⌝⦄ := by
  classical
  let Bears : policy.Rule → Prop := fun r =>
    AuthzProof.Covers r.scope d.name ∧ ∃ key ∈ d.key :: d.extra_keys.val, key ∈ r.keys.val
  have walk := fun keys : alloc.vec.Vec name.Text => loop_partial
    (body := fun (x : Iter policy.Rule × alloc.vec.Vec name.Text × alloc.vec.Vec policy.Evaluation) =>
      server.Read.require_facts_loop.body d.name k.srv.handlers keys x.1 x.2.1 x.2.2)
    (fun x => (∀ t, t ∈ keys.val ↔ t ∈ d.key :: d.extra_keys.val) ∧ ∃ before, k.rules.val = before ++ x.1.remaining ∧
      Gathered k.srv.handlers.predicates.val (before.filter fun r => decide (Bears r)) x.2.1.val x.2.2.val)
    (fun x => if x.1 = true then Gathered k.srv.handlers.predicates.val (k.rules.val.filter fun r => decide (Bears r)) x.2.1.val x.2.2.val
      else ∃ r ∈ k.rules.val, Bears r ∧ ∃ p, r.predicate = some p ∧ p ∉ k.srv.handlers.predicates.val)
    (by
      rintro ⟨it, ps, es⟩ ⟨keyed, before, all, ok⟩
      dsimp only at all ok ⊢
      unfold server.Read.require_facts_loop.body
      returned [option_clone_spec]
      case vc1.success.h_1 =>
        simp only [if_true]; rw [all, Next.last ‹_› ‹_›, List.append_nil]; exact ok
      all_goals
        have step := Next.more ‹_› ‹_›
        rw [step] at all
      all_goals first
        | (refine ⟨keyed, before ++ [_], by rw [all]; exact (List.append_assoc _ [_] _).symm, ?_⟩
           have bears : Bears _ := ⟨‹_ ↔ AuthzProof.Covers _ _›.mp ‹_›, by
             obtain ⟨key, m, h⟩ := (‹_ = true ↔ ∃ key ∈ keys.deref.val, _›).mp ‹_›; exact ⟨key, (keyed key).mp m, h⟩⟩
           rw [List.filter_append, List.filter_cons_of_pos (by simpa using bears), List.filter_nil]
           first
           | (refine ok.plain ‹_› ?_; simp_all [fact]; done)
           | (refine ok.predicate _ (‹_ ↔ _ ∈ k.srv.handlers.predicates.deref.val›.mp ‹_›) ?_ ‹_› ?_ <;> simp_all [fact]; done))
        | (refine ⟨keyed, before ++ [_], by rw [all]; exact (List.append_assoc _ [_] _).symm, ?_⟩
           rw [List.filter_append, List.filter_cons_of_neg, List.filter_nil, List.append_nil]
           · exact ok
           · simp only [decide_eq_true_eq]
             rintro ⟨a, key, m, h⟩
             have : key ∈ keys.deref.val := (keyed key).mpr m
             grind)
        | (try simp only [Bool.false_eq_true, if_false]
           refine ⟨_, all ▸ List.mem_append_right _ (List.mem_cons_self ..), ⟨‹_ ↔ AuthzProof.Covers _ _›.mp ‹_›, ?_⟩, _, ‹_›, ?_⟩
           · obtain ⟨key, m, h⟩ := (‹_ = true ↔ ∃ key ∈ keys.deref.val, _›).mp ‹_›; exact ⟨key, (keyed key).mp m, h⟩
           · exact mt ‹_ ↔ _ ∈ k.srv.handlers.predicates.deref.val›.mpr ‹_›))
  unfold server.Read.require_facts server.Read.require_facts_loop
  returned [collect_spec, walk]
  · exact ⟨‹_›, [], by rw [same]; rfl, ⟨by simp, by simp [clear], by simp [clear]⟩⟩
  · rename_i out ended
    have rules : k.bearing d.name (d.key :: d.extra_keys.val) = k.rules.val.filter fun r => decide (Bears r) := by
      unfold Case.bearing; congr
    simp only [rules]
    refine ⟨?_, _, _, rfl, fun yes => ?_⟩
    · split at ended
      · rename_i yes
        simp only [yes, true_iff]
        rintro ⟨r, m, p, e, no⟩; exact no (ended.known r m p e)
      · rename_i no
        obtain ⟨r, m, b, p, e, missing⟩ := ended
        refine ⟨fun yes => (no yes).elim, fun known => (known ?_).elim⟩
        exact ⟨r, List.mem_filter.mpr ⟨m, by simpa using b⟩, p, e, missing⟩
    · rw [if_pos yes] at ended; exact ⟨ended.predicates, ended.evaluations⟩

/-! ## Who may learn that a row is absent -/

/-- The pattern that names exactly one resource. -/
def exactly (n : name.Name) : domain.Pattern := ⟨⟨n.segments.val.map .Literal, by simpa using n.segments.2⟩⟩

theorem binds_exactly {p : domain.Pattern} {n} : Binds p n ↔ Overlaps p (exactly n) := by
  simp only [Binds, Hierarchy.Reaches, Overlaps, exactly, List.length_map, List.getElem_map, domain.Atom.Literal.injEq]
  constructor
  · rintro ⟨⟨_, lit⟩, len⟩
    exact ⟨len.symm, fun i hp hq u v a b => (lit i hq hp u a).symm.trans b⟩
  · rintro ⟨len, lit⟩
    exact ⟨⟨by omega, fun i hi hj v a => (lit i hj hi v _ a rfl).symm⟩, len.symm⟩

/-- A binding names a resource through one of its patterns. -/
def Names (b : descriptor.Binding) (n : name.Name) : Prop := ∃ q ∈ b.patterns.val, ∃ p, Case.Site b q p ∧ Binds p n

theorem names_spec (b : descriptor.Binding) : ⦃⌜True⌝⦄ descriptor.Binding.target_patterns b
    ⦃⇓? v => ⌜Regular b.patterns.val → ∀ n, (∃ p ∈ v.deref.val, Binds p n) ↔ Names b n⌝⦄ :=
  partial_iff.mpr fun _ v e regular n => by
    simp only [Names, binds_exactly]; exact of_ok (target_patterns_spec b) trivial e regular _

theorem names_at {b : descriptor.Binding} {t} {v : Slice domain.Pattern} (regular : Regular b.patterns.val) (h : b.target = t)
    (x : Regular b.patterns.val → ∀ n, (∃ p ∈ v.val, Binds p n) ↔ Names { b with target := t } n) :
    ∀ n, (∃ p ∈ v.val, Binds p n) ↔ Names b n := by subst h; exact x regular

open scoped Classical in
/-- One unconditional requirement of a List holds above the row. -/
def ListsThere (target : name.Name) (r : descriptor.Requirement) : Prop :=
  ∃ site : name.Name, (if r.binding.target = .Root then site.segments.val = [] else Above target site) ∧
    (site.segments.val = [] ∨ Names r.binding site) ∧ Established k.rules.val r.permission.key site

theorem in_domain_spec (v : Slice domain.Pattern) (n) : ⦃⌜True⌝⦄ server.in_domain v n
    ⦃⇓? b => ⌜b = true ↔ ∃ p ∈ v.val, Binds p n⌝⦄ := lawful (ServerScans.in_domain_exact v n)

theorem preview_spec (key) (n : name.Name) : ⦃⌜True⌝⦄ policy.preview k.rules key n k.errors
    ⦃⇓? v => ⌜v = .Allowed ↔ Established k.rules.val key n⌝⦄ := by
  obtain ⟨v, h, _, ok, _⟩ := preview_of_laws ruleLaws k.rules key n k.errors
  exact lawful ⟨v, h, ok⟩

theorem root_spec : ⦃⌜True⌝⦄ name.Name.root ⦃⇓? n => ⌜n.segments.val = []⌝⦄ :=
  partial_iff.mpr fun _ _ e => by cases e; rfl

theorem at_root_spec (n : name.Name) : ⦃⌜True⌝⦄ name.Name.is_root n ⦃⇓? b => ⌜b = true ↔ n.segments.val = []⌝⦄ :=
  partial_iff.mpr fun _ _ e => by cases e; simp

theorem name_same {a b : name.Name} (h : a.segments.val = b.segments.val) : a = b := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; cases Slice.val_inj h; rfl

/-- The List is authorized at one place, so its requirement holds there or nowhere. -/
theorem lists_root {target site r} (h : r.binding.target = .Root) (at' : site.segments.val = []) :
    ListsThere k target r ↔ Established k.rules.val r.permission.key site := by
  constructor
  · rintro ⟨s, a, _, e⟩; rw [if_pos h] at a; exact name_same (a.trans at'.symm) ▸ e
  · exact fun e => ⟨site, by rw [if_pos h]; exact at', .inl at', e⟩

theorem lists_above {target site r} (h : r.binding.target ≠ .Root) (at' : Above target site) :
    ListsThere k target r ↔ (site.segments.val = [] ∨ Names r.binding site) ∧
      Established k.rules.val r.permission.key site := by
  constructor
  · rintro ⟨s, a, e⟩; rw [if_neg h] at a; exact name_same (a.trans at'.symm) ▸ e
  · exact fun e => ⟨site, by rw [if_neg h]; exact at', e⟩

attribute [local spec high] parent_exact root_spec in_domain_spec at_root_spec

theorem can_disclose_spec (m : descriptor.Method) (target : name.Name)
    (regular : ∀ r ∈ m.requirements.val, Regular r.binding.patterns.val) :
    ⦃⌜True⌝⦄ server.can_disclose k.rules m target k.errors
    ⦃⇓? b => ⌜b = true ↔ Case.unconditional m ≠ [] ∧ ∀ r ∈ Case.unconditional m, ListsThere k target r⌝⦄ := by
  have look := preview_spec k
  have walk := fun parent (h : Above target parent) => loop_partial
    (body := fun (x : Iter descriptor.Requirement × Bool) => server.can_disclose_loop.body k.rules k.errors parent x.1 x.2)
    (fun x => ∃ before, m.requirements.val = before ++ x.1.remaining ∧
      (x.2 = true ↔ before.filter (fun r => r.condition.isNone) ≠ []) ∧
      ∀ r ∈ before.filter (fun r => r.condition.isNone), ListsThere k target r)
    (fun b => b = true ↔ Case.unconditional m ≠ [] ∧ ∀ r ∈ Case.unconditional m, ListsThere k target r)
    (by
      rintro ⟨it, proved⟩ ⟨before, same, flag, ok⟩
      dsimp only at same flag ok ⊢
      unfold server.can_disclose_loop.body
      returned [look, names_spec]
      all_goals clear look
      case vc1.success.h_1 =>
        have all : before = m.requirements.val := by rw [same, Next.last ‹_› ‹_›, List.append_nil]
        subst all
        rw [flag]; exact ⟨fun h => ⟨h, ok⟩, fun h => h.1⟩
      case vc2.success.h_2.isTrue =>
        rw [Next.more ‹_› ‹_›] at same
        exact passed_over (P := ListsThere k target) same (by assumption) flag ok
      all_goals
        rw [Next.more ‹_› ‹_›] at same
        have turn := regular _ (by rw [same]; exact List.mem_append_right _ (List.mem_cons_self ..))
        have here := by
          first
          | exact lists_root k (target := target) ‹descriptor.Binding.target _ = descriptor.Target.Root› ‹_ = []›
          | exact lists_above k (target := target) (by rw [‹descriptor.Binding.target _ = _›]; exact nofun) h
        first
        | have bound := names_at turn ‹_› ‹Regular _ → ∀ n, _ ↔ Names _ n› parent
        | have bound := names_at turn rfl ‹Regular _ → ∀ n, _ ↔ Names _ n› parent
        | skip
        first
        | (refine unobserved (P := ListsThere k target) same ‹_› ?_; rw [here]; grind)
        | (refine observed (P := ListsThere k target) same ‹_› ok ?_; rw [here]; grind)
        | (simp only [true_iff]
           simpa only [true_iff] using observed (P := ListsThere k target) same ‹_› ok (by rw [here]; grind)))
  unfold server.can_disclose server.can_disclose_loop
  returned [walk]
  · simp_all [Case.unconditional]
  · exact ⟨[], rfl, by simp, by simp⟩

theorem may_report_spec (c : request.Check) (target)
    (regular : ∀ m ∈ k.srv.catalog.methods.val, ∀ r ∈ m.requirements.val, Regular r.binding.patterns.val) :
    ⦃⌜True⌝⦄ server.Server.may_report_missing k.srv k.rules c target ⦃⇓? b => ⌜b = true ↔ k.ListsAbove c target⌝⦄ := by
  let Lists : descriptor.Method → Prop := fun m =>
    (∃ a, m.address = some a ∧ a.operation = .List ∧ a.resource_type = c.permission.resource_type) ∧
      Case.unconditional m ≠ [] ∧ ∀ r ∈ Case.unconditional m, ListsThere k target r
  have walk := loop_partial
    (body := fun it => server.Server.may_report_missing_loop.body k.errors k.rules c target it)
    (fun it => ∃ before, k.srv.catalog.methods.val = before ++ it.remaining ∧ ∀ m ∈ before, ¬ Lists m)
    (fun b => b = true ↔ ∃ m ∈ k.srv.catalog.methods.val, Lists m)
    (by
      rintro it ⟨before, all, no⟩
      have seen := fun m => (partial_iff (P := True) (r := server.can_disclose k.rules m target k.errors)
        (Q := fun b => m ∈ it.remaining → (b = true ↔ Case.unconditional m ≠ [] ∧ ∀ r ∈ Case.unconditional m, ListsThere k target r))).mpr
          fun _ _ e h => of_ok (can_disclose_spec k m target (regular m (all ▸ List.mem_append_right _ h))) trivial e
      unfold server.Server.may_report_missing_loop.body
      returned [seen]
      all_goals clear seen
      case vc1.success.h_1 =>
        have : before = k.srv.catalog.methods.val := by rw [all, Next.last ‹_› ‹_›, List.append_nil]
        subst this; simpa using no
      all_goals
        have step := Next.more ‹_› ‹_›
        rw [step] at all
        first
        | (simp only [true_iff]
           refine ⟨_, all ▸ List.mem_append_right _ (List.mem_cons_self ..), ?_⟩
           grind)
        | (refine ⟨before ++ [_], by rw [all]; exact (List.append_assoc _ [_] _).symm, fun m h => ?_⟩
           rcases List.mem_append.mp h with h | h
           · exact no m h
           · cases List.mem_singleton.mp h; grind))
  unfold server.Server.may_report_missing server.Server.may_report_missing_loop
  returned [walk]
  exact ⟨[], rfl, by simp⟩

end
end AuthzProof.Answer
