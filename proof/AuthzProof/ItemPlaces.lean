module
public import AuthzProof.AdviceAgreed
public import AuthzProof.PlanRequires
public import AuthzProof.CreatingMethods

/-! §4.2. **Each item that creates names one place.** An item gets an address only from the shape of its method. In a batch that creates, that
    is the parent written in the item's own request, and there the name of many parents is no name. -/

@[expose] public section
open Aeneas.Bounded authz alloc.vec
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.ItemPlaces
open Binder GuardsEnforced PlanPlaces PlanNames RequestAddress AddressBindingRanges

/-! ### Where an item's address comes from -/

variable {P : request.Address → Prop} {m : request.Message} {d : descriptor.Method} {w : descriptor.Writer} {aliases : alias.Aliases}

/-- Whatever address an item has is one of these. What its request says about a missing resource is not read yet. -/
def Of (P : request.Address → Prop) (xs : List request.Item) : Prop := ∀ it ∈ xs, (∀ t, it.address = some t → P t) ∧ it.allow_missing = false

theorem Of.set {xs : List request.Item} {i : Nat} {old new : request.Item} (h : Of P xs) (at_ : xs[i]? = some old) (same : new.address = old.address)
    (still : new.allow_missing = old.allow_missing) : Of P (xs.set i new) := fun it mt => by
  rcases List.mem_or_eq_of_mem_set mt with old_ | rfl
  · exact h it old_
  · rw [same, still]; exact h old (List.mem_of_getElem? at_)

theorem Of.wide {xs : List request.Item} {n : Nat} (h : Of P xs) : Of P (xs ++ List.replicate n EmptyItem) := fun it mt => by
  rcases List.mem_append.mp mt with old | new
  · exact h it old
  · rw [List.eq_of_mem_replicate new]; exact ⟨nofun, rfl⟩

theorem Of.padded {xs : List request.Item} {i : Std.Usize} {out} (h : Of P xs) (r : Reserved xs i (true, out)) : Of P out.val := by rw [r.2]; exact h.wide

theorem Of.appended {per i c ops xs} {b : ChecksAndItems} (h : Of P xs) (a : Appended per i c ops xs b) : Of P b.2.val := by
  unfold Appended at a
  split at a
  · obtain ⟨_, _, res, at_, _, _, _, eq⟩ := a; rw [eq]; exact (h.padded res).set at_ rfl rfl
  · rw [a.2]; exact h

theorem Of.guard {i upsert g text a b} (h : Of P a.2.val) (s : GuardStepOf w i upsert g text aliases a b) : Of P b.2.val := by
  obtain ⟨_, mid, _, add, rest⟩ := s
  have here := h.appended add
  split at rest
  · split at rest
    · obtain ⟨_, _, more⟩ := rest; exact here.appended more
    all_goals subst rest; exact here
  · subst rest; exact here

theorem Of.guards {i upsert text gs a b} (h : Of P a.2.val) (s : GuardStepsOf w i upsert text aliases gs a b) : Of P b.2.val := by
  induction s with
  | nil => exact h
  | cons one _ ih => exact ih (h.guard one)

theorem Of.names {i upsert gs ns a b} (h : Of P a.2.val) (s : NameStepsOf w i upsert gs aliases ns a b) : Of P b.2.val := by
  induction s with
  | nil => exact h
  | cons one _ ih => exact ih (h.guards one)

theorem Of.wrote {i before} {out : WriterOutput} (h : Of P before.1.2.val) (s : WriterStepOf m d w i aliases before out) : Of P out.2.2.1.val := by
  obtain ⟨_, _, _, _, _, _, _, _, _, steps, _, its⟩ := s
  have here := h.names steps
  split at its
  · obtain ⟨_, _, res, at_, _, _, eq⟩ := its; rw [eq]; exact (here.padded res).set at_ rfl rfl
  · rw [its]; exact here

theorem Of.marked {per i bad was now} {a b : alloc.vec.Vec request.Item} (h : Of P a.val) (s : WriterMarkOf per i bad was a now b) : Of P b.val := by
  unfold WriterMarkOf at s
  split at s
  · split at s
    · obtain ⟨_, _, res, at_, eq, _⟩ := s; rw [eq]; exact (h.padded res).set at_ rfl rfl
    · rw [s.1]; exact h
  · rw [s.1]; exact h

theorem Of.loop {count i st bad} {out : WriterOutput} (h : Of P st.1.2.val) (s : WriterLoopOf m d w aliases count i st bad out) : Of P out.2.2.1.val := by
  induction s with
  | done => exact h
  | step _ _ one mark _ ih => exact ih ((h.wrote one).marked mark)

theorem Of.checked {r container i xs ys} (h : Of P xs) (s : ItemChecksOf m d r container i aliases xs ys) : Of P ys := by
  unfold ItemChecksOf at s
  split at s
  · obtain ⟨_, at_, _, _, eq⟩ := s; rw [eq]; exact h.set at_ rfl rfl
  · obtain ⟨_, _, _, at_, _, _, _, _, eq⟩ := s; rw [eq]; exact h.set at_ rfl rfl

theorem Of.gathered {r container count i xs ys} (h : Of P xs) (s : CollectItemsOf m d r container aliases count i xs ys) : Of P ys := by
  induction s with
  | done => exact h
  | step _ _ res _ _ upd _ ih =>
    refine ih ?_
    split at upd
    · exact (h.padded res).checked upd
    · rw [upd]; exact h.padded res

theorem Of.collected {r a b} (h : Of P a.2.val) (s : CollectRequirementOf m d r aliases a b) : Of P b.2.val := by
  unfold CollectRequirementOf at s
  split at s
  · obtain ⟨_, _, _, _, s⟩ := s
    split at s
    · rcases s with ⟨_, _, e⟩ | ⟨_, e⟩ <;> rw [e] <;> exact h
    · exact h.gathered s.2
  · rcases s with ⟨_, _, _, _, e⟩ | ⟨_, e⟩ <;> rw [e] <;> exact h

theorem Of.named {b container count i xs ys} (h : Of P xs) (s : NamedItemsOf m d b container aliases count i xs ys)
    (found : ∀ i t, ItemAddressOf m d b container i aliases t → P t.1) : Of P ys := by
  induction s with
  | done => exact h
  | step _ _ here res at_ _ ih =>
    refine ih fun it mt => ?_
    rcases List.mem_or_eq_of_mem_set mt with old | rfl
    · exact h.padded res it old
    · exact ⟨fun t e => by cases e; exact found _ _ here, (h.padded res _ (List.mem_of_getElem? at_)).2⟩

/-- An item's address is the one its method's shape reads for it. Last, the item learns whether its resource may be missing. -/
theorem item_read {plan} (h : FullPlan d m aliases plan) : ∀ it ∈ plan.items.val,
    (∀ t, it.address = some t → ∃ a container i, d.address = some a ∧ a.binding.per_item = true ∧ ∃ hidden, ItemAddressOf m d a.binding container i aliases (t, hidden)) ∧
      ∃ i old, old.allow_missing = false ∧ GoneAfter m d i old it.allow_missing := by
  obtain ⟨first, out, _, items2, items3, items4, _, _, _, items5, _, _, _, _, _, collected, applied, _, _, _, _, reserved, named, split_, _, _, final, _, rfl⟩ := h
  generalize goal : (fun t => ∃ a container i, d.address = some a ∧ a.binding.per_item = true ∧ ∃ hidden, ItemAddressOf m d a.binding container i aliases (t, hidden)) = Q
  have one : Of Q first.2.val := by
    have start : Of Q InitialChecks.2.val := fun _ m => (List.not_mem_nil m).elim
    clear applied
    unfold ReqLoopOf at collected
    generalize InitialChecks = a at collected start
    generalize d.requirements.val = rs at collected
    induction collected with
    | ready => exact start
    | check step _ ih => exact ih (start.collected step)
  have two : Of Q out.2.2.1.val := by
    unfold WriterAppliedOf at applied
    split at applied
    · subst applied; exact one
    · obtain ⟨_, _, loop⟩ := applied; exact one.loop loop
  have three : Of Q items2.val := by
    unfold BatchReserved at reserved
    split at reserved
    · rw [reserved]; exact two
    · obtain ⟨_, _, eq⟩ := reserved; rw [eq]; exact two.wide
  have four : Of Q items3.val := by
    unfold BindItemAddressesOf at named
    split at named
    · rw [named]; exact three
    · rename_i a at_
      split at named
      · rename_i per
        obtain ⟨container, _, _, _, steps⟩ := named
        exact three.named steps fun i t here => by rw [← goal]; exact ⟨a, container, i, at_, per.1, t.2, here⟩
      · rw [named]; exact three
  have five : Of Q items4.val := by
    split at split_
    · rw [split_.2]; exact fun it mt => four it (List.dropLast_subset _ mt)
    · rw [split_.1]; exact four
  intro it mt
  obtain ⟨j, lt, at_⟩ := List.getElem_of_mem mt
  have lt' : j < items4.val.length := by rw [← final.count]; exact lt
  have here := final.items ⟨j, Nat.lt_trans lt items5.bound⟩ _ it (List.getElem?_eq_getElem lt') (List.getElem?_eq_some_iff.mpr ⟨lt, at_⟩)
  have old := five _ (List.getElem_mem lt')
  subst goal
  exact ⟨fun t e => old.1 t (here.address ▸ e), _, _, old.2, here.gone⟩

/-- Only an item of a BatchDelete may find its resource missing. -/
theorem item_allows {plan} (h : FullPlan d m aliases plan) : ∀ it ∈ plan.items.val, it.allow_missing = true → Standard d .BatchDelete := fun it mt allow => by
  obtain ⟨_, _, no, gone⟩ := (item_read h it mt).2
  unfold GoneAfter at gone
  split at gone
  · rw [gone, no] at allow; cases allow
  · exact (gone.mp allow).1

/-! ### A name without wildcards -/

/-- At most one place, and the server knows it. -/
def Single (a : request.Address) : Prop := a ≠ .Unknown ∧ ∀ q, a ≠ .Wildcard q

theorem located_single {b : descriptor.Binding} {bytes a} (small : ∀ p ∈ b.patterns.val, p.atoms.val.length ≤ 256) (plain : b.wildcard_variables.val = [])
    (h : PlanPlaces.Located b bytes a) : Single a := by
  have named {n} : Single (.Concrete n) := ⟨nofun, nofun⟩
  have none_ : Single .Unbound := ⟨nofun, nofun⟩
  have whole := h
  unfold PlanPlaces.Located at h
  split at h
  · rw [h]; exact none_
  rename_i size
  split at h
  · split at h
    · unfold RootParent at h; split at h <;> rw [h] <;> first | exact named | exact none_
    · rw [h]; exact none_
  rename_i some_
  split at h
  · obtain ⟨_, _, h⟩ := h
    unfold PlanPlaces.Concrete at h; split at h <;> rw [h] <;> first | exact named | exact none_
  obtain ⟨parts, ⟨split_, text⟩, ⟨p, q, first, narrow, rfl⟩ | ⟨rfl, _⟩⟩ := h
  case inr => exact none_
  rw [plain] at narrow
  have segs : ∀ s ∈ parts, s ≠ Dash ∧ Segment s.bytes.val := by
    unfold Narrows at narrow
    generalize p.atoms.val = ps at narrow
    generalize q.atoms.val = qs at narrow
    clear whole first text split_
    induction narrow with
    | nil => nofun
    | cons one _ ih =>
      intro s ms
      rcases List.mem_cons.mp ms with rfl | ms
      · cases one with
        | openId no => cases no
        | literal ne seg | id ne seg => exact ⟨ne, seg⟩
      · exact ih s ms
  have back : spelling parts = bytes := by unfold spelling; rw [split_]; exact List.intercalate_splitOn Slash
  have full : parts ≠ [] := by rintro rfl; exact some_ (back ▸ rfl)
  rw [← back] at whole
  rcases AliasViews.located_fits first.mem (small p first.mem) full (fun s ms => .inr (segs s ms).2) text (by rw [back]; exact Nat.le_of_not_gt size)
      (plain ▸ narrow) whole with ⟨_, e, _⟩ | ⟨_, _, _, _, _, dash⟩
  · cases e
  · exact ((segs _ dash).1 rfl).elim

theorem candidate_single {b : descriptor.Binding} {segments gaps a} (small : ∀ p ∈ b.patterns.val, p.atoms.val.length ≤ 256) (plain : b.wildcard_variables.val = [])
    (h : Candidate b segments gaps false a) : Single a := by
  rcases h with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, h⟩
  · exact ⟨nofun, nofun⟩
  unfold OnRanges at h
  split at h
  · obtain ⟨_, e, _⟩ := h; rw [e]; exact ⟨nofun, nofun⟩
  split at h
  · exact located_single small plain h
  · obtain ⟨_, e, _⟩ := h; rw [e]; exact ⟨nofun, nofun⟩

/-- Where a binding takes no wildcard, a name leads the server to one place, to none, or to one that is missing. -/
theorem read_single {b : descriptor.Binding} {s entries x} (small : ∀ p ∈ b.patterns.val, p.atoms.val.length ≤ 256) (plain : b.wildcard_variables.val = [])
    (h : AddressRead b s (.Verified entries) x) : Single x.address := by
  change ResolvedName b s.bytes.val _ x at h
  unfold ResolvedName at h
  split at h
  · exact located_single small plain h.2.2.2
  obtain ⟨_, _, h⟩ := h
  split at h
  · rw [h.2.2.2]; exact ⟨nofun, nofun⟩
  obtain ⟨r, resolved, h⟩ := h
  unfold Settles at h
  split at h
  · obtain ⟨_, _, _, h⟩ := h
    unfold Routed at h
    rw [ite_eq_right (by rw [AliasViews.verified_known resolved]; exact Bool.noConfusion)] at h
    split at h
    · exact located_single small plain h
    · exact candidate_single small plain h
  obtain ⟨absent, out, _, h⟩ := h
  split at h
  · obtain ⟨_, found, h⟩ := h
    split at h
    · rw [h.1]; exact candidate_single small plain out
    · rw [h.1]; exact located_single small plain found
  · rw [h.1]; exact candidate_single small plain out

/-- **Where a method creates, each item has one place**, or none that can be named. -/
theorem creating_single {entries plan} (shape : SchemaRules.Creates d) (small : ∀ a, d.address = some a → SchemaRules.SmallBinding a.binding)
    (h : FullPlan d m (.Verified entries) plan) {a} (at_ : d.address = some a) (creates : a.operation = .Create ∨ a.operation = .BatchCreate) :
    ∀ it ∈ plan.items.val, ∀ t, it.address = some t → Single t := fun it mt t e => by
  obtain ⟨a', _, _, at', per, _, here⟩ := (item_read h it mt).1 t e
  cases at_.symm.trans at'
  unfold ItemAddressOf at here
  rcases (shape a at_ creates).2.2 per with root | ⟨parent, plain⟩
  · rw [root] at here; cases here; exact ⟨nofun, nofun⟩
  rw [parent] at here
  obtain ⟨_, _, _, _, _, _, _, ⟨source, read, address, target, _, _, made⟩, eq⟩ := here
  unfold PlanAddress.Targeted at target
  rw [parent] at target
  cases eq
  rw [made]
  dsimp only
  rw [show address = source.address from target]
  exact read_single (small a at_).brief plain read

#print axioms creating_single
end AuthzProof.ItemPlaces
