module
public import AuthzProof.GuardValidation

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

def InsertName (v : Vec Text) (x : Text) : Ans (Vec Text) → Prop :=
  Pick (x ∈ v.val) (Ok v) (Adds v x Ok)

def WritableTarget (s : Schema) (v : Vec Text) (c : descriptor.schema.Column) :
    Ans (Vec Text) → Prop :=
  Pick (c.kind.val = 11)
    (Then (BehaviorFlag c ⟨3, by decide⟩) fun output =>
      Pick (output = true) (Ok v) <|
      match c.type_name with
      | none => Refuse .InvalidField
      | some x =>
        Pick (CatalogInterpret.FirstMatch (fun m : Message => m.name = x) s.messages.val none)
          (Refuse .UnresolvedType) (InsertName v x))
    (Ok v)

theorem writable_target_gives (s : Schema) (v : Vec Text) (c : descriptor.schema.Column)
    (fit : Fit c.options) (room : v.val.length + 1 < UScalarTy.Usize.size) :
    Gives Settled (descriptor.field_guards.collect_writable_target s c v)
      (WritableTarget s v c) := by
  unfold descriptor.field_guards.collect_writable_target WritableTarget
  refine pick_iff ⟨fun h => by rw [h], fun h => UScalar.val_inj h⟩ ?_ (fun _ => ret .ok)
  intro _
  refine tries (output_only_gives c fit) ?_ (fun _ => ⟨_, rfl, .err⟩)
  intro output _
  refine pick (fun _ => ret .ok) ?_
  intro _
  cases tn : c.type_name with
  | none => exact ret .err
  | some x =>
    obtain ⟨found, run, spec⟩ := CatalogInterpret.schema_message_exact s x
    refine known run ?_
    dsimp only
    cases found with
    | none =>
      rw [pick_true spec]
      exact ret .err
    | some m =>
      rw [pick_false (fun h => firstMatch_none_not_some h spec)]
      simp only [show core.option.Option.is_none (some m) = false from rfl,
        Bool.false_eq_true, ite_false]
      obtain ⟨b, run', mem⟩ := CatalogRegisterMethodExact.field_text_contains_exact
        (alloc.vec.Vec.deref v) x
      refine known run' (pick_iff mem (fun _ => ret .ok) ?_)
      intro _
      exact known (textClone x) (push_gives room fun _ _ => ret .ok)

private def QueueBound (all : List Text) (v : Vec Text) : Prop :=
  v.val.Nodup ∧ v.val ⊆ all

private theorem QueueBound.insert {all v x w} (h : QueueBound all v) (hx : x ∈ all)
    (add : InsertName v x (.Ok w)) : QueueBound all w := by
  rcases add with ⟨_, same⟩ | ⟨fresh, z, hz, same⟩
  · cases same; exact h
  cases same
  unfold QueueBound
  rw [hz]
  exact ⟨List.nodup_append.mpr ⟨h.1, by simp, by
    intro a ha b hb eq
    cases List.mem_singleton.mp hb
    exact fresh (eq ▸ ha)⟩, by
      intro y hy
      rcases List.mem_append.mp hy with old | new
      · exact h.2 old
      cases List.mem_singleton.mp new
      exact hx⟩

private theorem QueueBound.room {all v} (h : QueueBound all v)
    (cap : all.length + 1 < UScalarTy.Usize.size) : v.val.length + 1 < UScalarTy.Usize.size :=
  Nat.lt_of_le_of_lt (Nat.succ_le_succ (h.1.length_le_of_subset h.2)) cap

private theorem QueueBound.target {all v} {s : Schema} {c w} (h : QueueBound all v)
    (covered : ∀ m ∈ s.messages.val, m.name ∈ all)
    (step : WritableTarget s v c (.Ok w)) : QueueBound all w := by
  rcases step with ⟨_, step⟩ | ⟨_, same⟩
  · obtain ⟨output, _, pick⟩ := Then.ok step
    rcases pick with ⟨_, same⟩ | ⟨_, rest⟩
    · cases same; exact h
    cases tn : c.type_name with
    | none => rw [tn] at rest; cases rest
    | some x =>
      rw [tn] at rest
      rcases rest with ⟨_, bad⟩ | ⟨existsName, ins⟩
      · cases bad
      apply h.insert _ ins
      obtain ⟨found, _, spec⟩ := CatalogInterpret.schema_message_exact s x
      cases found with
      | none => exact (existsName spec).elim
      | some m =>
        have eq : m.name = x := FirstMatch.some_name (p := fun m : Message => m.name = x) spec
        rw [← eq]
        exact covered m (FirstMatch.mem spec)
  · cases same; exact h

def Seed (v : Vec Text) (r : Resource) : Ans (Vec Text) → Prop :=
  Pick (r.message.val = []) (Ok v) (InsertName v r.message)

private theorem seeds (rs : Slice Resource) (all : List Text)
    (covered : ∀ r ∈ rs.val, r.message ∈ all) (cap : all.length + 1 < UScalarTy.Usize.size) :
    Gives (fun v o => o = .Ok v) (descriptor.field_guards.collect_resource_messages rs)
      (Goes Seed Ok (alloc.vec.Vec.new _) rs.val) := by
  refine indexed (body := fun x => descriptor.field_guards.collect_resource_messages_loop.body rs x.1 x.2)
    (V := fun v o => o = .Ok v) (step := Seed) (stop := Ok) rs Prod.mk
    (fun _ v => QueueBound all v) (fun i eq v _ => ?_)
    (fun i j r xs v lt idx next inv => ⟨?_, ?_⟩) _ ⟨by simp, by simp⟩
  · unfold descriptor.field_guards.collect_resource_messages_loop.body
    simp only [ite_eq_right (show ¬ i < Slice.len rs from Nat.not_lt_of_ge (Nat.le_of_eq eq.symm))]
    exact ret (.done rfl)
  · unfold descriptor.field_guards.collect_resource_messages_loop.body
    have get : Slice.index_usize rs i = .ok r := index_known idx
    simp only [ite_eq_left (show i < Slice.len rs from lt), get, bind_ok, textClone,
      descriptor.field_guards.push_resource_message, textIsEmpty, advance_known i j next]
    by_cases empty : r.message.val = []
    · simp only [empty, decide_true, ↓reduceIte, bind_ok]
      rw [Seed, pick_true empty]
      exact ret .on
    rw [Seed, pick_false empty]
    simp only [decide_eq_false empty, Bool.false_eq_true, ite_false,
      descriptor.field_guards.push_unique_text]
    obtain ⟨b, run, mem⟩ := CatalogRegisterMethodExact.field_text_contains_exact
      (alloc.vec.Vec.deref v) r.message
    change b = true ↔ r.message ∈ v.val at mem
    rw [run]
    cases b with
    | true =>
      rw [InsertName, pick_true (mem.mp rfl)]
      exact ret .on
    | false =>
      rw [InsertName, pick_false (fun e => Bool.false_ne_true (mem.mpr e))]
      simp only [bind_ok, Bool.false_eq_true, ite_false, textClone]
      exact push_gives (inv.room cap) fun _ _ => ret .on
  · intro w step
    rcases step with ⟨_, same⟩ | ⟨_, ins⟩
    · cases same; exact inv
    exact inv.insert (covered r (List.mem_of_getElem? idx)) ins

private theorem keeps_queue {α : Type} {step : Vec Text → α → Ans (Vec Text) → Prop}
    {v w xs all} (h : Goes step Ok v xs (.Ok w)) (inv : QueueBound all v)
    (keep : ∀ x ∈ xs, ∀ u z, QueueBound all u → step u x (.Ok z) → QueueBound all z) :
    QueueBound all w := by
  induction xs generalizing v with
  | nil =>
    cases h with
    | nil same => cases same; exact inv
  | cons x xs ih =>
    cases h with
    | on first rest =>
      exact ih rest (keep x (by simp) _ _ inv first)
        fun y hy => keep y (List.mem_cons_of_mem _ hy)

private theorem extend_writable {s : Schema} {all : List Text}
    (covered : ∀ m ∈ s.messages.val, m.name ∈ all)
    (cap : all.length + 1 < UScalarTy.Usize.size) (m : Message)
    (fit : ∀ c ∈ m.fields.val, Fit c.options) {v} (inv : QueueBound all v) :
    Gives Settled (descriptor.field_guards.extend_writable_messages s m v)
      (Goes (WritableTarget s) Ok v m.fields.val) := by
  refine indexed (body := fun x => descriptor.field_guards.extend_writable_messages_loop.body s m x.1 x.2)
    (V := Settled) (step := WritableTarget s) (stop := Ok) m.fields Prod.mk
    (fun _ u => QueueBound all u) (fun i eq u _ => ?_)
    (fun i j c xs u lt idx next h => ⟨?_, fun _ st => h.target covered st⟩) v inv
  · unfold descriptor.field_guards.extend_writable_messages_loop.body
    simp only [ite_eq_right (show ¬ i < alloc.vec.Vec.len m.fields from Nat.not_lt_of_ge (Nat.le_of_eq eq.symm))]
    exact ret (.done .ok)
  · unfold descriptor.field_guards.extend_writable_messages_loop.body
    simp only [ite_eq_left (show i < alloc.vec.Vec.len m.fields from lt)]
    refine known (index_known idx) ?_
    obtain ⟨r, _, run, val, spec⟩ := writable_target_gives s u c
      (fit c (List.mem_of_getElem? idx)) (h.room cap)
    rw [run]
    cases val with
    | ok =>
      rw [advance_known i j next]
      exact ⟨_, _, rfl, .on, spec⟩
    | err => exact ⟨_, _, rfl, .err .err, spec⟩

def Expand (s : Schema) (v : Vec Text) (x : Text) (o : Ans (Vec Text)) : Prop :=
  (∃ m, CatalogInterpret.FirstMatch (fun m : Message => m.name = x) s.messages.val (some m) ∧
    Goes (WritableTarget s) Ok v m.fields.val o) ∨
  (CatalogInterpret.FirstMatch (fun m : Message => m.name = x) s.messages.val none ∧
    o = .Err .UnresolvedType)

inductive Explore (s : Schema) : Vec Text → Nat → Ans (Vec Text) → Prop
  | finish {v : Vec Text} {i} : v.val.length ≤ i → Explore s v i (.Ok v)
  | error {v : Vec Text} {i x e} : v.val[i]? = some x → Expand s v x (.Err e) → Explore s v i (.Err e)
  | visit {v : Vec Text} {i x w o} : v.val[i]? = some x → Expand s v x (.Ok w) →
      Explore s w (i+1) o → Explore s v i o

def Writable (s : Schema) (rs : Slice Resource) (o : Ans (Vec Text)) : Prop :=
  ∃ v, Goes Seed Ok (alloc.vec.Vec.new _) rs.val (.Ok v) ∧ Explore s v 0 o

private theorem expand_turn {s : Schema} {all : List Text}
    (covered : ∀ m ∈ s.messages.val, m.name ∈ all)
    (cap : all.length + 1 < UScalarTy.Usize.size)
    (fit : ∀ m ∈ s.messages.val, ∀ c ∈ m.fields.val, Fit c.options)
    {v} (inv : QueueBound all v) (i j : Std.Usize) (lt : i.val < v.val.length)
    (next : j.val = i.val + 1) :
    Gives (Advanced Prod.mk Eq j)
      (descriptor.field_guards.writable_messages_loop.body s v i)
      (Expand s v v.val[i.val]) := by
  let x := v.val[i.val]
  have idx := index_known (v := v) (i := i) (List.getElem?_eq_getElem lt)
  obtain ⟨found, run, spec⟩ := CatalogInterpret.schema_message_exact s x
  unfold descriptor.field_guards.writable_messages_loop.body
  simp only [ite_eq_left (show i < alloc.vec.Vec.len v from lt), idx, bind_ok,
    textClone, advance_known i j next]
  change descriptor.schema.Schema.message s v.val[i.val] = _ at run
  rw [run]
  cases found with
  | none =>
    refine ⟨_, _, rfl, .err rfl, fun o => ⟨?_, fun h => Or.inr ⟨spec, h⟩⟩⟩
    rintro (⟨m, someM, _⟩ | ⟨_, h⟩)
    · exact (firstMatch_none_not_some spec someM).elim
    exact h
  | some m =>
    obtain ⟨r, b, call, val, q⟩ := extend_writable covered cap m (fit m (FirstMatch.mem spec)) inv
    have iff : ∀ o, Expand s v x o ↔ o = b := by
      intro o
      rw [← q]
      constructor
      · rintro (⟨m', first, go⟩ | ⟨noneM, _⟩)
        · cases FirstMatch.some_unique first spec
          exact go
        · exact (firstMatch_none_not_some noneM spec).elim
      exact fun go => Or.inl ⟨m, spec, go⟩
    simp only [bind_ok, call]
    cases val with
    | ok => exact ⟨_, _, rfl, .on, iff⟩
    | err => exact ⟨_, _, rfl, .err rfl, iff⟩

private theorem explore_scan {s : Schema} {all : List Text}
    (covered : ∀ m ∈ s.messages.val, m.name ∈ all)
    (cap : all.length + 1 < UScalarTy.Usize.size)
    (fit : ∀ m ∈ s.messages.val, ∀ c ∈ m.fields.val, Fit c.options)
    (fuel : Nat) (v : Vec Text) (i : Std.Usize) (inv : QueueBound all v)
    (budget : i.val + fuel = UScalarTy.Usize.size) :
    Gives Eq (iterate (fun z : Vec Text × Std.Usize =>
      descriptor.field_guards.writable_messages_loop.body s z.1 z.2) fuel (v,i))
      (Explore s v i.val) := by
  induction fuel generalizing v i with
  | zero => have := i.bound; omega
  | succ n ih =>
    by_cases lt : i.val < v.val.length
    · let j : Std.Usize := ⟨i.val + 1, by have := v.bound; omega⟩
      have idx := List.getElem?_eq_getElem lt
      obtain ⟨_, _, run, val, q⟩ := expand_turn covered cap fit inv i j lt rfl
      cases val with
      | @on w =>
        have step := (q _).mpr rfl
        have inv' : QueueBound all w := by
          rcases step with ⟨m, _, go⟩ | ⟨_, bad⟩
          · exact keeps_queue go inv fun _ _ _ _ h st => h.target covered st
          cases bad
        rw [iterate, run]
        refine (ih w j inv' (by dsimp [j]; omega)).same fun o => ⟨?_, fun h => .visit idx step h⟩
        intro h
        cases h with
        | finish => omega
        | error here bad =>
          rw [idx] at here
          cases here
          cases (q _).mp bad
        | visit here st rest =>
          rw [idx] at here
          cases here
          cases (q _).mp st
          exact rest
      | @err c e same =>
        cases same
        rw [iterate, run]
        refine ⟨_, _, rfl, rfl, fun o => ⟨?_, fun h => h ▸ .error idx ((q _).mpr rfl)⟩⟩
        intro h
        cases h with
        | finish => omega
        | error here bad =>
          rw [idx] at here
          cases here
          exact (q _).mp bad
        | visit here st _ =>
          rw [idx] at here
          cases here
          cases (q _).mp st
    · have over := Nat.le_of_not_lt lt
      have body : descriptor.field_guards.writable_messages_loop.body s v i =
          .ok (.done (.Ok v)) := by
        unfold descriptor.field_guards.writable_messages_loop.body
        simp only [ite_eq_right (show ¬ i < alloc.vec.Vec.len v from lt)]
      rw [iterate, body]
      refine ⟨_, _, rfl, rfl, fun o => ⟨?_, fun h => h ▸ .finish over⟩⟩
      intro h
      cases h with
      | finish => rfl
      | error here _ | visit here _ _ => rw [List.getElem?_eq_none over] at here; cases here

theorem writable_gives {s : Schema} (_linked : Linked s)
    (fit : ∀ m ∈ s.messages.val, ∀ c ∈ m.fields.val, Fit c.options)
    (rs : Slice Resource)
    (room : rs.val.length + s.messages.val.length + 1 < UScalarTy.Usize.size) :
    Gives Eq (descriptor.field_guards.writable_messages s rs) (Writable s rs) := by
  let all := rs.val.map (·.message) ++ s.messages.val.map (·.name)
  have coverR : ∀ r ∈ rs.val, r.message ∈ all := fun r hr =>
    List.mem_append.mpr (.inl (List.mem_map.mpr ⟨r, hr, rfl⟩))
  have coverM : ∀ m ∈ s.messages.val, m.name ∈ all := fun m hm =>
    List.mem_append.mpr (.inr (List.mem_map.mpr ⟨m, hm, rfl⟩))
  have cap : all.length + 1 < UScalarTy.Usize.size := by simpa [all] using room
  obtain ⟨v, _, run, rfl, spec⟩ := seeds rs all coverR cap
  have start := (spec _).mpr rfl
  have inv : QueueBound all v := by
    refine keeps_queue start ⟨by simp, by simp⟩ ?_
    intro r hr u w h st
    rcases st with ⟨_, same⟩ | ⟨_, ins⟩
    · cases same; exact h
    exact h.insert (coverR r hr) ins
  have scan : ∀ i : Std.Usize,
      Gives Eq (descriptor.field_guards.writable_messages_loop s v i) (Explore s v i.val) :=
    fun i => explore_scan coverM cap fit (UScalarTy.Usize.size - i.val) v i inv
      (Nat.add_sub_of_le (Nat.le_of_lt i.bound))
  unfold descriptor.field_guards.writable_messages
  refine known run ((scan ⟨0, by decide⟩).same fun o => ⟨?_, fun h => ⟨v, start, h⟩⟩)
  rintro ⟨w, hw, walk⟩
  cases (spec _).mp hw
  exact walk

end AuthzProof.SchemaRules
#print axioms AuthzProof.SchemaRules.writable_gives
