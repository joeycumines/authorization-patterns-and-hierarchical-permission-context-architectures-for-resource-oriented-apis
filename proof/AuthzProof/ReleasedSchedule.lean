module
public import AuthzProof.Preparation
public import AuthzProof.PendingDemand

/-! §4.3. **No open check is forgotten.** A check the rules alone do not settle is put to the host as a task that
    asks exactly that: the same key, the same name or range, and for a batch the same request. Whatever is
    scheduled afterwards leaves the question in place. -/

@[expose] public section
open Aeneas.Bounded authz server.flow
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.Released
open Enforcement Gives SchemaRules Grants

/-- A task that still asks everything another did: the same one, or a read of the same row for more reasons. -/
def Extends (t u : server.flow.Task) : Prop :=
  u = t ∨ (∀ n ∈ t.needs.val, n ∈ u.needs.val) ∧ ∃ d e, t.work = .Read d ∧ u.work = .Read e ∧ e.target = d.target

def Grown (ts us : Tasks) : Prop := ∀ (j : Nat) t, ts.val[j]? = some t → ∃ u, us.val[j]? = some u ∧ Extends t u

theorem Extends.refl (t : server.flow.Task) : Extends t t := .inl rfl
theorem Extends.trans {t u v : server.flow.Task} (a : Extends t u) (b : Extends u v) : Extends t v := by
  rcases a with rfl | ⟨n, d, e, td, ue, s⟩
  · exact b
  rcases b with rfl | ⟨n', d', e', ud, ve, s'⟩
  · exact .inr ⟨n, d, e, td, ue, s⟩
  · cases ue.symm.trans ud; exact .inr ⟨fun x m => n' x (n x m), d, e', td, ve, s'.trans s⟩
theorem Grown.refl (ts : Tasks) : Grown ts ts := fun _ t h => ⟨t, h, .refl t⟩
theorem Grown.trans {a b c : Tasks} (h : Grown a b) (k : Grown b c) : Grown a c := fun j t at_ => by
  obtain ⟨u, au, e⟩ := h j t at_; obtain ⟨v, av, e'⟩ := k j u au; exact ⟨v, av, e.trans e'⟩
theorem Grown.length {a b : Tasks} (h : Grown a b) : a.val.length ≤ b.val.length := Nat.le_of_not_lt fun lt => by
  obtain ⟨_, at_, _⟩ := h _ _ (List.getElem?_eq_getElem lt)
  exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp at_).1
theorem Grown.append {ts us : Tasks} {t} (h : us.val = ts.val ++ [t]) : Grown ts us := fun j x at_ =>
  ⟨x, by rw [h, List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_, .refl x⟩

/-- What the task asks is whether check `c`, one of `cs`, holds on behalf of `item`. -/
def Asks (s : server.Server) (a : server.Authority) (m : descriptor.Method) (cs : Checks) (item : Option Std.Usize) (c : request.Check)
    (t : server.flow.Task) : Prop :=
  match c.address with
  | .Concrete n => (∃ d, t.work = .Read d ∧ d.target.path = n.path) ∧
      ∃ need ∈ t.needs.val, need.key = c.permission.key ∧ need.item = item ∧ need.order.val < core.num.Usize.MAX.val ∧
        (need.disclose_missing = true → ReportsMissing s a.rules.val c n) ∧ (need.addressed = true → Enforcement.Addressed m c cs)
  | .Wildcard q => t.needs.val = [] ∧
      ((ResourceTarget c.target ∧ t.work = .Resolve c.permission.key q) ∨ (¬ ResourceTarget c.target ∧ t.work = .FilterParents c.permission.key q))
  | _ => False

theorem Asks.kept {s a m cs item c t u} (h : Asks s a m cs item c t) (e : Extends t u) : Asks s a m cs item c u := by
  rcases e with rfl | ⟨needs, d', e', td, ue, tar⟩
  · exact h
  unfold Asks at h ⊢
  cases addr : c.address <;> rw [addr] at h <;> dsimp only at h ⊢
  case Concrete n =>
    obtain ⟨⟨d, w, p⟩, need, m, rest⟩ := h
    cases w.symm.trans td
    exact ⟨⟨e', ue, by rw [tar]; exact p⟩, need, needs need m, rest⟩
  case Wildcard q => rcases h with ⟨_, ⟨_, w⟩ | ⟨_, w⟩⟩ <;> cases w.symm.trans td

def Asked (s : server.Server) (a : server.Authority) (m : descriptor.Method) (cs : Checks) (item : Option Std.Usize) (c : request.Check) (ts : Tasks) : Prop :=
  ∃ (j : Nat) (t : _), ts.val[j]? = some t ∧ Asks s a m cs item c t
theorem Asked.kept {s a m cs item c ts us} (h : Asked s a m cs item c ts) (g : Grown ts us) : Asked s a m cs item c us := by
  obtain ⟨j, t, at_, k⟩ := h; obtain ⟨u, au, e⟩ := g j t at_; exact ⟨j, u, au, k.kept e⟩

/-- What a check may ask for: a row, the one resource a wildcard names, or the parents that a search check covers. -/
def Ordinary (m : descriptor.Method) (cs : Checks) (t : server.flow.Task) : Prop :=
  match t.work with
  | .Read _ | .Resolve _ _ => True
  | .FilterParents key q => t.needs.val = [] ∧ ∃ c ∈ cs.val, SearchCheck m c ∧ c.address = .Wildcard q ∧ c.permission.key = key
  | _ => False

/-- Only the tasks may differ, none was dropped, and the new ones ask what a check may ask. -/
def Adds (m : descriptor.Method) (cs : Checks) (p q : Pending) : Prop :=
  q = {p with tasks := q.tasks} ∧ Grown p.tasks q.tasks ∧ ∀ t ∈ q.tasks.val, t ∈ p.tasks.val ∨ Ordinary m cs t
theorem Adds.refl {m cs} (p : Pending) : Adds m cs p p := ⟨rfl, .refl _, fun _ => .inl⟩
theorem Adds.trans {m cs} {p q r : Pending} (a : Adds m cs p q) (b : Adds m cs q r) : Adds m cs p r :=
  ⟨b.1.trans (congrArg (fun u : Pending => {u with tasks := r.tasks}) a.1), a.2.1.trans b.2.1, fun t mt => (b.2.2 t mt).elim (a.2.2 t) .inr⟩

/-- No task proposes a new resource. -/
def NoDestination (ts : Tasks) : Prop := ∀ t ∈ ts.val, ∀ a b c d, t.work ≠ .Destination a b c d
/-- No task lists anything. -/
def NoItems (ts : Tasks) : Prop := ∀ t ∈ ts.val, ∀ a b, t.work ≠ .FilterItems a b
theorem Ordinary.keeps {m cs t} (h : Ordinary m cs t) : (∀ a b c d, t.work ≠ .Destination a b c d) ∧ ∀ a b, t.work ≠ .FilterItems a b := by
  unfold Ordinary at h
  exact ⟨fun _ _ _ _ e => by rw [e] at h; exact h, fun _ _ e => by rw [e] at h; exact h⟩
theorem Adds.no_destination {m cs p q} (h : Adds m cs p q) (old : NoDestination p.tasks) : NoDestination q.tasks := fun t mt => (h.2.2 t mt).elim (old t) (·.keeps.1)
theorem Adds.no_items {m cs p q} (h : Adds m cs p q) (old : NoItems p.tasks) : NoItems q.tasks := fun t mt => (h.2.2 t mt).elim (old t) (·.keeps.2)

theorem appended {P : server.flow.Task → Prop} {ts us : Tasks} {t} (e : us.val = ts.val ++ [t]) (h : P t) : ∀ x ∈ us.val, x ∈ ts.val ∨ P x := fun x mx => by
  rw [e] at mx
  exact (List.mem_append.mp mx).imp_right fun mx => by cases List.mem_singleton.mp mx; exact h

theorem add_task {m cs} {p : Pending} {t out} (h : AddTask p t out) (ok : Ordinary m cs t) : Adds m cs p out.2 ∧ ∃ j : Nat, out.2.tasks.val[j]? = some t := by
  obtain ⟨ts, e, rfl⟩ := h
  exact ⟨⟨rfl, .append e, appended e ok⟩, p.tasks.val.length, by change ts.val[_]? = _; rw [e]; simp⟩

theorem placed {m cs} {p : Pending} {n diag out} (h : Placement p n diag out) : Adds m cs p out.2 := by
  rcases h.2 with ⟨_, e⟩ | ⟨_, ts, e, eq⟩
  · rw [e]; exact .refl p
  · rw [eq]; exact ⟨rfl, .append e, appended e trivial⟩

theorem small {cs : Checks} {i : Std.Usize} (lt : i.val < cs.val.length) : i.val < core.num.Usize.MAX.val := by
  have := cs.bound
  have big : UScalarTy.Usize.size = core.num.Usize.MAX.val + 1 := by decide
  omega

theorem read_at {s a m cs item i c p diag n out} (h : ReadAt s a m cs item i c p diag n out) (addr : c.address = .Concrete n)
    (lt : i.val < cs.val.length) : Adds m cs p out.2 ∧ Asked s a m cs item c out.2.tasks := by
  obtain ⟨⟨k, q⟩, place, ad, addressed, t, atT, d, read, demand, req, vis, visible, needs, add, rfl⟩ := h
  have target := (required req).1
  have there : q.tasks.val[k.val]? = some t := atT
  have lt' := (List.getElem?_eq_some_iff.mp there).1
  have grown : Extends t {t with work := .Read demand, needs} :=
    .inr ⟨fun x mx => by change x ∈ needs.val; rw [add]; exact List.mem_append_left _ mx, d, demand, read, rfl, target⟩
  have put : (q.tasks.set k {t with work := .Read demand, needs}).val[k.val]? = some {t with work := .Read demand, needs} := by
    rw [Slice.set_val]; exact List.getElem?_set_self lt'
  refine ⟨(placed place).trans ⟨rfl, fun j x at_ => ?_, fun x mx => ?_⟩, k.val, _, put, ?_⟩
  · by_cases e : k.val = j
    · subst e; cases there.symm.trans at_; exact ⟨_, put, grown⟩
    · refine ⟨x, ?_, .refl x⟩
      change (q.tasks.set k _).val[j]? = _
      rw [Slice.set_val, List.getElem?_set_ne e]; exact at_
  · change x ∈ (q.tasks.set k _).val at mx
    rw [Slice.set_val] at mx
    rcases List.mem_or_eq_of_mem_set mx with mx | rfl
    · exact .inl mx
    · exact .inr trivial
  · unfold Asks; rw [addr]
    refine ⟨⟨demand, rfl, ?_⟩, ⟨c.permission.key, diag, item, i, vis, ad⟩, ?_, rfl, rfl, small lt, visible.mp, addressed.mp⟩
    · rw [target]
      obtain ⟨t', d', at', w, path⟩ := place.read
      cases atT.symm.trans at'; cases read.symm.trans w; exact path
    · change _ ∈ needs.val; rw [add]; exact List.mem_append_right _ List.mem_cons_self

/-- One check: if the rules leave it open, the task is there afterwards. -/
theorem one {s a m cs item i c p q} (h : ScheduleOne s a m cs item i c p (.Ok (),q)) (lt : i.val < cs.val.length) (mc : c ∈ cs.val) :
    Adds m cs p q ∧ (MethodPreview m c a.rules.val p.errors .Pending → Asked s a m cs item c q.tasks) := by
  rcases h with ⟨wait, diag, _, work⟩ | ⟨no, e⟩
  · suffices all : Adds m cs p q ∧ Asked s a m cs item c q.tasks from ⟨all.1, fun _ => all.2⟩
    unfold ObligationFor at work
    cases addr : c.address <;> rw [addr] at work <;> dsimp only at work
    case Concrete n => exact read_at work addr lt
    case Wildcard pat =>
      rcases work with ⟨res, _, _, _, _, add⟩ | ⟨no, ⟨search, add⟩ | ⟨_, bad⟩⟩
      · obtain ⟨adds, j, at_⟩ := add_task (m := m) (cs := cs) add trivial
        exact ⟨adds, j, _, at_, by unfold Asks; rw [addr]; exact ⟨rfl, .inl ⟨res, rfl⟩⟩⟩
      · obtain ⟨adds, j, at_⟩ := add_task (m := m) (cs := cs) add ⟨rfl, c, mc, search, addr, rfl⟩
        exact ⟨adds, j, _, at_, by unfold Asks; rw [addr]; exact ⟨rfl, .inr ⟨no, rfl⟩⟩⟩
      · cases bad
    all_goals cases work
  · cases e; exact ⟨.refl p, fun yes => (no yes).elim⟩

/-- Even a round of checks that ends early keeps what was asked before. -/
theorem one_adds {s a m cs item i c p out} (h : ScheduleOne s a m cs item i c p out) (lt : i.val < cs.val.length) (mc : c ∈ cs.val) : Adds m cs p out.2 := by
  obtain ⟨_ | _, q⟩ := out
  · exact (one h lt mc).1
  rcases h with ⟨_, diag, _, work⟩ | ⟨_, e⟩
  · unfold ObligationFor at work
    cases addr : c.address <;> rw [addr] at work <;> dsimp only at work
    case Concrete n => exact (read_at work addr lt).1
    case Wildcard pat =>
      rcases work with ⟨_, _, _, _, _, add⟩ | ⟨_, ⟨search, add⟩ | ⟨_, bad⟩⟩
      · exact (add_task add trivial).1
      · exact (add_task add ⟨rfl, c, mc, search, addr, rfl⟩).1
      · cases bad; exact .refl p
    all_goals cases work; exact .refl p
  · cases e

/-- **Every check the rules leave open is asked.** -/
theorem all_asked {s a m cs item p out} (h : Scheduled s a m cs item p out) : Adds m cs p out.2 ∧
    (out.1 = .Ok () → ∀ c ∈ cs.val, MethodPreview m c a.rules.val p.errors .Pending → Asked s a m cs item c out.2.tasks) := by
  suffices go : ∀ {n xs p out}, Walk (ScheduleOne s a m cs item) n xs p out → n + xs.length = cs.val.length → (∀ x ∈ xs, x ∈ cs.val) → Adds m cs p out.2 ∧
      (out.1 = .Ok () → ∀ c ∈ xs, MethodPreview m c a.rules.val p.errors .Pending → Asked s a m cs item c out.2.tasks) from
    go h (by simp) fun _ => id
  intro n xs p out walk
  induction walk with
  | nil => exact fun _ _ => ⟨.refl _, fun _ _ m => absurd m List.not_mem_nil⟩
  | @more i n x xs s' t out at_ head _ ih =>
    intro len mine
    simp only [List.length_cons] at len
    obtain ⟨adds, here⟩ := one head (by omega) (mine x List.mem_cons_self)
    obtain ⟨more, rest⟩ := ih (by omega) fun y my => mine y (List.mem_cons_of_mem _ my)
    refine ⟨adds.trans more, fun ok c mem open_ => ?_⟩
    have same : t.errors = s'.errors := by rw [adds.1]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (here open_).kept more.2.1
    · exact rest ok c mem (by rw [same]; exact open_)
  | stop at_ head =>
    intro len mine
    simp only [List.length_cons] at len
    exact ⟨one_adds head (by omega) (mine _ List.mem_cons_self), nofun⟩

#print axioms all_asked
end AuthzProof.Released
