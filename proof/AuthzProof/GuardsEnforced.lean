module
public import AuthzProof.AdviceAgreed

/-! §4.5. No guarded write goes unchecked. A standard writer computes, for each request, which fields that request writes. This module
    follows every guard on those fields to the finished plan, where it is a check on the target of the write, and from there to the
    answer: a guard the caller does not hold refuses the call, or its own request in a partial batch. -/

@[expose] public section
open Aeneas.Bounded authz
set_option linter.deprecated.syntax false

namespace AuthzProof.GuardsEnforced
open Gives Binder GuardRules AdviceAgreed AdviceOffer AdviceTruth Enforcement
open Authorization (Bound)
open scoped Classical

/-- The check is there. Only the key it is reported under may have changed. -/
def Within (c : request.Check) (cs : List request.Check) : Prop := ∃ k ∈ cs, { k with reported := c.reported } = c

/-- Request `i` is checked for `c`: on its own item, or on the call when the call writes one resource. -/
def Checks (per : Bool) (i : Nat) (c : request.Check) (ops : List request.Check) (items : List request.Item) : Prop :=
  if per then ∃ it, items[i]? = some it ∧ Within c it.checks.val else Within c ops

theorem Within.append {c cs ds} (h : Within c cs) : Within c (cs ++ ds) := by
  obtain ⟨k, m, e⟩ := h; exact ⟨k, List.mem_append_left _ m, e⟩

theorem Within.reported {d c cs ds} (h : Within c cs) (r : Reported d cs ds) : Within c ds := by
  obtain ⟨k, m, e⟩ := h
  rcases r with ⟨_, key, _, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨_, List.mem_map_of_mem m, e⟩
  · exact ⟨k, m, e⟩

/-- Everything checked before is still checked, for the call and for each request. -/
def Kept (a b : ChecksAndItems) : Prop := ∀ per i c, Checks per i c a.1.val a.2.val → Checks per i c b.1.val b.2.val

theorem Kept.trans {a b c} (h : Kept a b) (g : Kept b c) : Kept a c := fun per i x m => g per i x (h per i x m)
theorem Kept.refl {a} : Kept a a := fun _ _ _ m => m

/-- Checks are only ever added, to the call or to a request. -/
theorem kept_grown {a b : ChecksAndItems} (ops : ∀ c, Within c a.1.val → Within c b.1.val)
    (items : ∀ (i : Nat) c, (∃ it, a.2.val[i]? = some it ∧ Within c it.checks.val) → ∃ it, b.2.val[i]? = some it ∧ Within c it.checks.val) : Kept a b := fun per i c h => by
  cases per
  · exact ops c h
  · exact items i c h

theorem padded_kept {xs : List request.Item} {i : Std.Usize} {out} (h : Reserved xs i (true, out)) {j : Nat} {it} (at_ : xs[j]? = some it) : out.val[j]? = some it := by
  rw [h.2, List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_

theorem set_kept {xs : List request.Item} {i j : Nat} {c : request.Check} {old new : request.Item} (here : xs[i]? = some old)
    (more : Within c old.checks.val → Within c new.checks.val) (h : ∃ it, xs[j]? = some it ∧ Within c it.checks.val) :
    ∃ it, (xs.set i new)[j]? = some it ∧ Within c it.checks.val := by
  obtain ⟨it, at_, w⟩ := h
  by_cases e : i = j
  · subst e
    cases here.symm.trans at_
    exact ⟨new, by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1], more w⟩
  · exact ⟨it, by rw [List.getElem?_set_ne e]; exact at_, w⟩

theorem appended {per i c} {a b : ChecksAndItems} (h : Appended per i c a.1.val a.2.val b) : Kept a b ∧ Checks per i.val c b.1.val b.2.val := by
  unfold Appended at h
  cases per with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    exact ⟨kept_grown (fun _ m => by rw [h.1]; exact m.append) fun _ _ m => by rw [h.2]; exact m, by
      rw [h.1]; exact ⟨c, List.mem_append_right _ List.mem_cons_self, rfl⟩⟩
  | true =>
    simp only [ite_true] at h
    obtain ⟨padded, it, res, here, ops, checks, grew, eq⟩ := h
    refine ⟨kept_grown (fun _ m => by rw [ops]; exact m) fun j x ⟨old, at_, w⟩ => ?_, ?_⟩
    · rw [eq]; exact set_kept here (fun w => by change Within x checks.val; rw [grew]; exact w.append) ⟨old, padded_kept res at_, w⟩
    · rw [eq]
      refine ⟨{ it with checks }, ?_, c, ?_, rfl⟩
      · rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1]
      · change c ∈ checks.val; rw [grew]; exact List.mem_append_right _ List.mem_cons_self

/-- The guard is checked where request `i` writes: on the resource it names, or on the parent it creates in. An upsert can create
    the resource too, so it is checked on both. -/
def Guarded (w : descriptor.Writer) (upsert : Bool) (g : descriptor.Permission) (text : Str) (aliases : alias.Aliases) (i : Nat)
    (ops : List request.Check) (items : List request.Item) : Prop :=
  (∃ c, BindsName AddressRead w.binding g text aliases c ∧ Checks w.binding.per_item i c ops items) ∧
  (NeedsParentCheck w upsert → ∀ path, w.binding.target = .Resource path →
    ∃ c, BindsName AddressRead (ParentBinding w.binding path) g text aliases c ∧ Checks w.binding.per_item i c ops items)

theorem Guarded.kept {w upsert g text aliases i} {a b : ChecksAndItems} (h : Guarded w upsert g text aliases i a.1.val a.2.val)
    (k : Kept a b) : Guarded w upsert g text aliases i b.1.val b.2.val := by
  obtain ⟨⟨c, x, y⟩, up⟩ := h
  exact ⟨⟨c, x, k _ _ _ y⟩, fun n path t => let ⟨c, x, y⟩ := up n path t; ⟨c, x, k _ _ _ y⟩⟩

theorem guard_step {w : descriptor.Writer} {i upsert g text aliases a b} (h : GuardStepOf w i upsert g text aliases a b) :
    Kept a b ∧ Guarded w upsert g text aliases i.val b.1.val b.2.val := by
  obtain ⟨c, mid, binds, add, rest⟩ := h
  obtain ⟨kept, here⟩ := appended add
  split at rest <;> rename_i need
  · cases t : w.binding.target <;> rw [t] at rest <;> dsimp only at rest
    case Resource path =>
      obtain ⟨pc, binds', add'⟩ := rest
      obtain ⟨kept', here'⟩ := appended add'
      refine ⟨kept.trans kept', ⟨c, binds, kept' _ _ _ here⟩, fun _ path' t' => ?_⟩
      cases t.symm.trans t'; exact ⟨pc, binds', here'⟩
    all_goals subst rest; exact ⟨kept, ⟨c, binds, here⟩, fun _ path' t' => by rw [t] at t'; cases t'⟩
  · subst rest; exact ⟨kept, ⟨c, binds, here⟩, fun yes => (need yes).elim⟩

theorem guard_steps {w : descriptor.Writer} {i upsert text aliases gs a b} (h : GuardStepsOf w i upsert text aliases gs a b) :
    Kept a b ∧ ∀ g ∈ gs, Guarded w upsert g text aliases i.val b.1.val b.2.val := by
  induction h with
  | nil => exact ⟨.refl, nofun⟩
  | cons one _ ih =>
    obtain ⟨kept, here⟩ := guard_step one
    refine ⟨kept.trans ih.1, fun g m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact here.kept ih.1
    · exact ih.2 g m

theorem name_steps {w : descriptor.Writer} {i upsert gs aliases ns a b} (h : NameStepsOf w i upsert gs aliases ns a b) :
    Kept a b ∧ ∀ n ∈ ns, ∀ g ∈ gs, Guarded w upsert g n aliases i.val b.1.val b.2.val := by
  induction h with
  | nil => exact ⟨.refl, nofun⟩
  | cons one _ ih =>
    obtain ⟨kept, here⟩ := guard_steps one
    refine ⟨kept.trans ih.1, fun n m g mg => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact (here g mg).kept ih.1
    · exact ih.2 n m g mg

/-- What the plan owes request `i`: every guard on a field it writes, on every name it gives its target. -/
def Owed (m : request.Message) (d : descriptor.Method) (w : descriptor.Writer) (aliases : alias.Aliases) (i : Std.Usize)
    (ops : List request.Check) (items : List request.Item) : Prop :=
  ∃ s r names, WriterSelectionOf m d w i s ∧ TriggeredBy m d w s r ∧ WriterNamesOf m d w i names ∧
    ∀ n ∈ names.val, ∀ g ∈ r.guards.val, Guarded w s.upsert g n aliases i.val ops items

theorem Owed.kept {m d w aliases i} {a b : ChecksAndItems} (h : Owed m d w aliases i a.1.val a.2.val) (k : Kept a b) :
    Owed m d w aliases i b.1.val b.2.val := by
  obtain ⟨s, r, names, x, y, z, all⟩ := h
  exact ⟨s, r, names, x, y, z, fun n mn g mg => (all n mn g mg).kept k⟩

theorem writer_step {m d} {w : descriptor.Writer} {i aliases a sels} {out : WriterOutput} (h : WriterStepOf m d w i aliases (a, sels) out) :
    Kept a (out.2.1, out.2.2.1) ∧ Owed m d w aliases i out.2.1.val out.2.2.1.val := by
  obtain ⟨s, r, names, mid, selected, triggered, _, _, named, steps, op, its⟩ := h
  obtain ⟨kept, all⟩ := name_steps steps
  have last : Kept mid (out.2.1, out.2.2.1) := by
    refine kept_grown (fun _ m => by dsimp only; rw [op]; exact m) fun j c h => ?_
    dsimp only
    split at its
    · obtain ⟨padded, it, res, here, cs, rep, eq⟩ := its
      rw [eq]
      obtain ⟨old, at_, w⟩ := h
      exact set_kept here (fun w => w.reported rep) ⟨old, padded_kept res at_, w⟩
    · rw [its]; exact h
  exact ⟨kept.trans last, Owed.kept (a := mid) (b := (out.2.1, out.2.2.1)) ⟨s, r, names, selected, triggered, named, all⟩ last⟩

theorem mark_step {per i step bad xs bad' ys ops} (h : WriterMarkOf per i step bad xs bad' ys) : Kept (ops, xs) (ops, ys) := by
  unfold WriterMarkOf at h
  refine kept_grown (fun _ => id) fun j c w => ?_
  dsimp only at w ⊢
  split at h
  · split at h
    · obtain ⟨padded, it, res, here, eq, _⟩ := h
      obtain ⟨old, at_, w⟩ := w
      rw [eq]; exact set_kept here id ⟨old, padded_kept res at_, w⟩
    · rw [h.1]; exact w
  · rw [h.1]; exact w

theorem writer_loop {m d} {w : descriptor.Writer} {aliases count i st bad} {out : WriterOutput} (h : WriterLoopOf m d w aliases count i st bad out) :
    Kept st.1 (out.2.1, out.2.2.1) ∧ ∀ j : Std.Usize, i ≤ j.val → j.val < count → Owed m d w aliases j out.2.1.val out.2.2.1.val := by
  induction h with
  | done le => exact ⟨.refl, fun j a b => by omega⟩
  | @step ci sels sb op1 it1 sels1 bad bad2 it2 out i lt one mark _ ih =>
    obtain ⟨kept, here⟩ := writer_step one
    have on := (mark_step (ops := op1) mark).trans ih.1
    refine ⟨kept.trans on, fun j a b => ?_⟩
    rcases Nat.eq_or_lt_of_le a with e | more
    · cases UScalar.val_inj e; exact here.kept (a := (op1, it1)) (b := (out.2.1, out.2.2.1)) on
    · exact ih.2 j more b

theorem names_some {m d w i names} (h : WriterNamesOf m d w i names) : names.val ≠ [] := by
  unfold WriterNamesOf WriterNames at h
  cases t : w.binding.target <;> simp only [t] at h
  · rw [h]; exact nofun
  all_goals
    split at h
    · obtain ⟨_, _, h⟩ := h
      have := h.count.1
      intro e; rw [e] at this; simp at this
    · obtain ⟨_, _, h⟩ := h
      rw [h]; exact nofun

/-! ## The finished plan -/

/-- Every item keeps its checks. -/
def SameChecks (xs ys : List request.Item) : Prop := ∀ (j : Nat) it, xs[j]? = some it → ∃ it', ys[j]? = some it' ∧ it'.checks = it.checks

theorem SameChecks.trans {xs ys zs} (h : SameChecks xs ys) (g : SameChecks ys zs) : SameChecks xs zs := fun j it at_ => by
  obtain ⟨u, au, eu⟩ := h j it at_; obtain ⟨v, av, ev⟩ := g j u au; exact ⟨v, av, ev.trans eu⟩
theorem SameChecks.refl {xs} : SameChecks xs xs := fun _ it at_ => ⟨it, at_, rfl⟩
theorem SameChecks.padded {xs ys : List request.Item} : SameChecks xs (xs ++ ys) := fun j it at_ =>
  ⟨it, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_, rfl⟩

theorem reserved_same {m d xs} {ys : alloc.vec.Vec request.Item} (h : BatchReserved m d xs ys) : SameChecks xs ys.val := by
  unfold BatchReserved at h
  split at h
  · rw [h]; exact .refl
  · obtain ⟨_, _, h⟩ := h; rw [h]; exact .padded

theorem named_same {m d b container aliases count i xs ys} (h : NamedItemsOf m d b container aliases count i xs ys) : SameChecks xs ys := by
  induction h with
  | done => exact .refl
  | @step at' _ _ _ _ _ _ _ _ _ res here _ ih =>
    refine SameChecks.trans (fun j old at_ => ?_) ih
    have wide := padded_kept res at_
    by_cases e : at'.val = j
    · subst e
      cases here.symm.trans wide
      exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1, rfl⟩
    · exact ⟨old, by rw [List.getElem?_set_ne e]; exact wide, rfl⟩

theorem addresses_same {m d aliases xs ys} (h : BindItemAddressesOf m d aliases xs ys) : SameChecks xs ys := by
  unfold BindItemAddressesOf at h
  split at h
  · rw [h]; exact .refl
  · split at h
    · obtain ⟨_, _, _, _, h⟩ := h
      exact named_same h
    · rw [h]; exact .refl

theorem final_same {m d defect xs part initial} {out : ItemVector × Bool} (h : FinalItems m d defect xs part initial out) : SameChecks xs out.1.val := fun j it at_ => by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have lt' : j < out.1.val.length := by rw [h.count]; exact lt
  have new := List.getElem?_eq_getElem lt'
  exact ⟨_, new, (h.items ⟨j, Nat.lt_trans lt' out.1.bound⟩ it _ at_ new).checks⟩

/-- What the checks were bound to stays in the finished plan, unless the batch names no request at all. -/
theorem finished {m d aliases plan} (h : FullPlan d m aliases plan) : ∃ (first : ChecksAndItems) (out : WriterOutput), ReqLoopOf m d aliases first ∧
    WriterAppliedOf m d aliases first out ∧ (∀ c, Within c out.2.1.val → Within c plan.operation.val) ∧ (¬ IsEmptyBatch m d → Kept (out.2.1, out.2.2.1) (plan.operation, plan.items)) := by
  obtain ⟨first, out, op2, items2, items3, items4, blank, parent, part, items5, invalid, target, allow, validate, _, collected, applied, _, _, _, ops, reserved, named, split_, _, _, final, _, rfl⟩ := h
  have call (c) (m : Within c out.2.1.val) : Within c op2.val := by
    rcases ops with ⟨_, rep⟩ | ⟨_, e⟩
    · exact m.reported rep
    · rw [e]; exact m
  refine ⟨first, out, collected, applied, call, fun some_item => kept_grown call fun j c ⟨it, at_, k⟩ => ?_⟩
  rw [ite_eq_right some_item] at split_
  obtain ⟨it', at', e⟩ := ((reserved_same reserved).trans (addresses_same named)).trans (split_.1 ▸ final_same final) j it at_
  exact ⟨it', at', e ▸ k⟩

/-- **Every guard on a written field is in the plan**, as a check on the target of its own request. -/
theorem plan_owed {m d aliases plan} {w : descriptor.Writer} (writes : d.writer = some w) (some_item : ¬ IsEmptyBatch m d) (h : FullPlan d m aliases plan) :
    ∃ count, WriterCountOf m d w count ∧ ∀ i : Std.Usize, i.val < count.val → Owed m d w aliases i plan.operation.val plan.items.val := by
  obtain ⟨first, out, _, applied, _, kept⟩ := finished h
  unfold WriterAppliedOf at applied
  rw [writes] at applied
  obtain ⟨count, counted, loop⟩ := applied
  exact ⟨count, counted, fun i lt => ((writer_loop loop).2 i (Nat.zero_le _) lt).kept (a := (out.2.1, out.2.2.1)) (b := (plan.operation, plan.items)) (kept some_item)⟩

/-! ## From a field to its guard -/

theorem firsts_key {ps : List descriptor.Permission} {p} (m : p ∈ ps) : ∃ q ∈ firsts ps, q.key = p.key := by
  induction ps with
  | nil => cases m
  | cons x ps ih =>
    unfold firsts
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨p, List.mem_cons_self, rfl⟩
    obtain ⟨q, mq, e⟩ := ih m
    by_cases same : q.key = x.key
    · exact ⟨x, List.mem_cons_self, same.symm.trans e⟩
    · exact ⟨q, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mq, decide_eq_true same⟩), e⟩

theorem triggered_guard {w : descriptor.Writer} {s : Asked} {r a b f g} (h : Triggered w s r) (written : Written w.operation w.shape.messages.val s a b)
    (here : Holds w.shape.messages.val a b f) (writable_ : f.excluded = false) (guard : f.guard = some g) : ∃ q ∈ r.guards.val, q.key = g.key := by
  rw [h.guards]
  refine firsts_key (List.mem_map.mpr ⟨((a, b), g), List.mem_filter.mpr ⟨?_, decide_eq_true written⟩, rfl⟩)
  exact List.mem_filterMap.mpr ⟨((a, b), f), mem_writable_iff.mpr ⟨here, writable_⟩, by simp [guard]⟩

/-! ## The answer -/

theorem binds_one {b p text aliases x y} (h : BindsName AddressRead b p text aliases x) (k : BindsName AddressRead b p text aliases y) : x = y := by
  obtain ⟨s, hs, t, ht, v, hv, rfl⟩ := h
  obtain ⟨s', hs', t', ht', v', hv', rfl⟩ := k
  cases RequestAddress.ResolvedName.unique hs hs'
  cases PlanAddress.Targeted.unique ht ht'
  cases hv.unique hv'
  rfl

theorem blocked_same {s m a item} {c k : request.Check} (e : { k with reported := c.reported } = c) (h : CheckBlocked s m a item c) : CheckBlocked s m a item k := by
  rw [← e] at h; exact h

/-- Request `i` gets nothing. The whole call is refused, or, where requests succeed or fail apart, this one fails with a denial or the
    operation's concealed fallback. A partial batch whose guard is checked on the call as a whole is refused with it. -/
def Withheld (s : server.Server) (a : server.Authority) (m : descriptor.Method) (per : Bool) (p : request.Plan) (i : Nat) (r : Reply) : Prop :=
  (¬ AdviceOffer.Apart m p → AdviceAgreed.Barred s a m p r) ∧
  (AdviceOffer.Apart m p → ∀ work out, work.statuses.val = [] → Batch work s a m p out → p.items.val ≠ [] →
    ∃ (b : BatchSetup) (v : BatchSetup.Slots), b.plan = p ∧ b.Finish v out ∧
      if per then ∃ st, v.2.1.val[i]? = some st ∧ (IsDenial st ∨ b.opFallback = st ∧ st ≠ none) else ∃ c ∈ p.operation.val, CheckBlocked s m a false c)

/-- The laws of an answer are stated beside a client's view. Only its catalog matters here. -/
private def view (s : server.Server) : client.Advice := ⟨s.store.catalog, alloc.vec.Vec.new _, ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, .GrantShaped⟩

theorem withheld {s : server.Server} {a m call aliases p r per i c} (bound : FullBody JsonBody s.store.catalog m call aliases (some p)) (prep : Prepare s a m p r)
    (checked : Checks per i c p.operation.val p.items.val) (blocked : ∀ item, CheckBlocked s m a item c) : Withheld s a m per p i r := by
  constructor
  · intro whole
    unfold Checks at checked
    split at checked
    · obtain ⟨it, at_, k, mk, e⟩ := checked
      exact blocked_barred (c := view s) bound whole (List.mem_append_right _ (List.mem_flatMap.mpr ⟨it, List.mem_of_getElem? at_, mk⟩)) (fun item => blocked_same e (blocked item)) prep
    · obtain ⟨k, mk, e⟩ := checked
      exact blocked_barred (c := view s) bound whole (List.mem_append_left _ mk) (fun item => blocked_same e (blocked item)) prep
  · intro apart work out fresh batch items
    obtain ⟨key, _, denial, _, mode, part, region, _, ⟨none_, _⟩ | ⟨_, pass⟩⟩ := batch
    · exact (items none_).elim
    let b : BatchSetup := ⟨work, s, a, m, p, key, denial, region, mode⟩
    obtain ⟨v, ⟨sts, stat, ruled⟩, finish⟩ := partial_statuses (b := b) (part.mpr ((apart_partial (c := view s) bound).mp apart)) pass
    refine ⟨b, v, rfl, finish, ?_⟩
    have start : v.2.1.val = sts := by rw [stat]; change work.statuses.val ++ sts = sts; rw [fresh]; rfl
    unfold Checks at checked
    split at checked
    · rw [ite_eq_left ‹_›, start]
      obtain ⟨it, at_, k, mk, e⟩ := checked
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      have lt' : i < sts.length := by rw [← ruled.length_eq]; exact lt
      have at' := List.getElem?_eq_getElem lt'
      obtain ⟨raw, u, law, _, hst⟩ := PlanPairs.each_at ruled at_ at'
      obtain ⟨st, same, denied, _⟩ := refused_item mk (blocked_same e (blocked true)) law
      refine ⟨_, at', ?_⟩
      rw [hst]
      unfold ItemFallback
      cases hfb : b.opFallback with
      | none => exact .inl denied
      | some fb =>
        dsimp only
        rw [ite_eq_left (.inl denied)]
        exact .inr ⟨rfl, nofun⟩
    · rw [ite_eq_right ‹_›]
      obtain ⟨k, mk, e⟩ := checked
      exact ⟨k, mk, blocked_same e (blocked false)⟩

/-- **§4.5. No guarded write without its guard.** Take any call to a method with a writer, one request of it, and a writable field that this
    request writes. The request names at least one target. For each name it gives, the guard's key is checked on that target, and on the parent
    too when the call may create the resource. If one of those checks fails, the request gets nothing. -/
theorem guarded_write {s : server.Server} {a : server.Authority} {call aliases m out msg} {w : descriptor.Writer} (known : Described s.store.catalog)
    (valid : ValidMappings s.store.catalog aliases) (called : Called s.store.catalog call m) (writes : m.writer = some w)
    (reads : ReadsBody JsonBody s.store.catalog.schema m call msg) (some_item : ¬ IsEmptyBatch msg m) (h : Answer Bound call aliases ⟨s, a⟩ out) :
    ∃ p r count, FullBody JsonBody s.store.catalog m call aliases (some p) ∧ Prepare s a m p r ∧ (out = match r with | .Ok _ => r | .Err e => .Err {e with alerts := a.alerts}) ∧
      WriterCountOf msg m w count ∧ ∀ i : Std.Usize, i.val < count.val → ∃ sel shared names, WriterSelectionOf msg m w i sel ∧ HoistedMaskOf msg m shared ∧ WriterNamesOf msg m w i names ∧ names.val ≠ [] ∧
        ∀ x y f g, Written w.operation w.shape.messages.val (sel.asked shared) x y → Holds w.shape.messages.val x y f → f.excluded = false → f.guard = some g →
          ∃ q : descriptor.Permission, q.key = g.key ∧ ∀ n ∈ names.val, ∀ c,
            (BindsName AddressRead w.binding q n (.Verified aliases) c ∨
              NeedsParentCheck w sel.upsert ∧ ∃ path, w.binding.target = .Resource path ∧ BindsName AddressRead (ParentBinding w.binding path) q n (.Verified aliases) c) →
            Checks w.binding.per_item i.val c p.operation.val p.items.val ∧
              ((∀ item, CheckBlocked s m a item c) → Withheld s a m w.binding.per_item p i.val r) := by
  obtain ⟨p, r, bound, prep, eq⟩ := read_call (c := view s) known rfl valid called reads h
  have ⟨msg', reads', base, made, fin⟩ := bound
  have := known.indexed
  cases reads_one reads reads'
  obtain ⟨id, items, _, rfl, kept⟩ := final_shape fin
  obtain ⟨count, counted, all⟩ := plan_owed writes some_item made
  refine ⟨_, r, count, bound, prep, eq, counted, fun i lt => ?_⟩
  obtain ⟨sel, wr, names, selected, ⟨shared, hoisted, triggered⟩, named, owed⟩ := all i lt
  refine ⟨sel, shared, names, selected, hoisted, named, names_some named, fun x y f g written here ok guard => ?_⟩
  obtain ⟨q, mq, key⟩ := triggered_guard triggered written here ok guard
  refine ⟨q, key, fun n mn c binds => ?_⟩
  have there : Checks w.binding.per_item i.val c base.operation.val base.items.val := by
    obtain ⟨⟨c', b', k⟩, up⟩ := owed n mn q mq
    rcases binds with b | ⟨need, path, t, b⟩
    · cases binds_one b b'; exact k
    · obtain ⟨c', b', k⟩ := up need path t
      cases binds_one b b'; exact k
  have there : Checks w.binding.per_item i.val c base.operation.val items.val := by
    unfold Checks at there ⊢
    split at there
    · rw [ite_eq_left ‹_›]
      obtain ⟨it, at_, rest⟩ := there
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      have at' := List.getElem?_eq_getElem (l := items.val) (i := i.val) (by rw [← kept.length_eq]; exact lt)
      obtain ⟨_, e⟩ := PlanPairs.each_at kept at_ at'
      exact ⟨_, at', by rw [e]; exact rest⟩
    · rw [ite_eq_right ‹_›]; exact there
  exact ⟨there, withheld bound prep there⟩

#print axioms guarded_write
end AuthzProof.GuardsEnforced
