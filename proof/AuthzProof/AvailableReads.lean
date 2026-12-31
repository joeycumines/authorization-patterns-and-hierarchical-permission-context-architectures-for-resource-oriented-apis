module
public import AuthzProof.ImportedTypes

/-! §4.2. Every resource that a requirement can name: the API's own, then those on messages, then those that files define. -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter (Iter)
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

/-- A resource that can be read defines its type. If it cannot be read, no other definition of that type agrees with it. -/
def Offer (message : Str) (a : KnownTypes) (v : Record) (o : Ans KnownTypes) : Prop :=
  ∃ d, ResourceDecl message v false d ∧ match d with
    | .Ok r => ∃ w, DefinedAs a r w ∧ Ok w o
    | .Err _ => ∃ name, Record.StringMeaning v (tag 1) name ∧ match name with
      | .Ok t => ∃ w, DisputedAs a t w ∧ Ok w o
      | .Err _ => Ok a o

def MessageResource (s : Schema) (a : KnownTypes) (m : Message) : Ans KnownTypes → Prop :=
  Within s m.file fun f => Then (ResourceOption s m f) fun
    | none => Ok a
    | some v => Offer m.name a v

/-- The resources a file defines by option, if it can see the extension. -/
def FileDefinitions (s : Schema) (f : descriptor.schema.File) : Ans (Vec Record) → Prop :=
  Pick (Described s (tag 1053) pb%"google.protobuf.FileOptions" pb%"google.api.ResourceDescriptor" true f) (Kids f.options (tag 1053)) (Ok (alloc.vec.Vec.new _))

def FileResource (s : Schema) (a : KnownTypes) (f : descriptor.schema.File) : Ans KnownTypes → Prop :=
  Then (FileDefinitions s f) fun defs => Goes (Offer (Str.ofBytes [])) Ok a defs.val

def OwnTypes (own : Vec Resource) : KnownTypes := ⟨own, Slice.len own, alloc.vec.Vec.new _⟩

def Gathers (s : Schema) (own : Vec Resource) : Ans KnownTypes → Prop :=
  Then (Goes (MessageResource s) Ok (OwnTypes own) s.messages.val) fun a => Goes (FileResource s) Ok a s.files.val

/-! ## Sizes -/

structure Grown (a : KnownTypes) (k : Nat) (w : KnownTypes) : Prop where
  own : w.local = a.local
  kept : a.resources.val.length ≤ w.resources.val.length
  resources : w.resources.val.length ≤ a.resources.val.length + k
  disputed : w.disputed.val.length ≤ a.disputed.val.length + k

/-- `k` more definitions can be added, and the API's own types are all there. -/
structure Roomy (a : KnownTypes) (k : Nat) : Prop where
  own : a.local.val ≤ a.resources.val.length
  resources : a.resources.val.length + k < UScalarTy.Usize.size
  disputed : a.disputed.val.length + k < UScalarTy.Usize.size

theorem Grown.refl {a k} : Grown a k a := ⟨rfl, Nat.le_refl _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

theorem Roomy.less {a k n} (h : Roomy a n) (le : k ≤ n) : Roomy a k :=
  ⟨h.own, Nat.lt_of_le_of_lt (Nat.add_le_add_left le _) h.resources, Nat.lt_of_le_of_lt (Nat.add_le_add_left le _) h.disputed⟩

theorem Roomy.after {a w k n} (h : Roomy a (k + n)) (g : Grown a k w) : Roomy w n := by
  obtain ⟨l, h, h'⟩ := h; obtain ⟨e, k, g, g'⟩ := g
  exact ⟨by rw [e]; omega, by omega, by omega⟩

theorem DefinedAs.grown {a r w} (h : DefinedAs a r w) : Grown a 1 w := by
  obtain ⟨_ | f, _, h⟩ := h
  · obtain ⟨l, d, q⟩ := h; exact ⟨l, by rw [q]; simp, by rw [q]; simp, by rw [d]; omega⟩
  · refine ⟨h.own, ?_, ?_, ?_⟩
    · rw [h.resources, List.length_append, List.length_map]; omega
    · rw [h.resources, List.length_append, List.length_map]; split <;> simp
    · rw [h.disputed]; split <;> simp

theorem DisputedAs.grown {a t w} (h : DisputedAs a t w) : Grown a 1 w := by
  refine ⟨h.own, by rw [h.resources]; exact Nat.le_refl _, by rw [h.resources]; omega, ?_⟩
  rw [h.disputed]; split <;> simp

theorem offer_grown {t a v w} (h : Offer t a v (.Ok w)) : Grown a 1 w := by
  obtain ⟨_ | _, _, h⟩ := h
  · obtain ⟨_, h, same⟩ := h; cases same; exact h.grown
  · obtain ⟨_ | _, _, h⟩ := h
    · obtain ⟨_, h, same⟩ := h; cases same; exact h.grown
    · cases h; exact .refl

theorem message_grown {s a m w} (h : MessageResource s a m (.Ok w)) : Grown a 1 w := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_ | v, _, h⟩ := Then.ok h
  · cases h; exact .refl
  · exact offer_grown h

theorem goes_grown {α : Type} {step : KnownTypes → α → Ans KnownTypes → Prop} (k : Nat) {a : KnownTypes} {xs : List α} {w}
    (one : ∀ x ∈ xs, ∀ a w, step a x (.Ok w) → Grown a k w) (h : Goes step Ok a xs (.Ok w)) : Grown a (xs.length * k) w := by
  induction xs generalizing a with
  | nil => cases h with | nil h => cases h; exact .refl
  | cons x xs ih =>
    cases h with
    | on st tail =>
      obtain ⟨l, u, g, g'⟩ := one x List.mem_cons_self _ _ st
      obtain ⟨l', u', t, t'⟩ := ih (fun x m => one x (List.mem_cons_of_mem _ m)) tail
      rw [List.length_cons, Nat.succ_mul]
      exact ⟨l'.trans l, by omega, by omega, by omega⟩

theorem messages_grown {s a ms w} (h : Goes (MessageResource s) Ok a ms (.Ok w)) : Grown a ms.length w := by
  simpa using goes_grown 1 (fun _ _ _ _ => message_grown) h

theorem offers_grown {t a xs w} (h : Goes (Offer t) Ok a xs (.Ok w)) : Grown a xs.length w := by
  simpa using goes_grown 1 (fun _ _ _ _ => offer_grown) h

theorem definitions_fit {s : Schema} {f : descriptor.schema.File} {defs}
    (sound : Sound f) (h : FileDefinitions s f (.Ok defs)) : ∀ d ∈ defs.val, Fit d := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · exact kids_fit sound.2.2.1 h
  · cases h
    intro d hd
    simp [alloc.vec.Vec.new] at hd

theorem definitions_count {s : Schema} {f : descriptor.schema.File} {defs}
    (sound : Sound f) (h : FileDefinitions s f (.Ok defs)) : defs.val.length ≤ 16777216 := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · exact Nat.le_trans (kids_count h) (Nat.le_trans (SchemaTotalBound.allCostAt_le_allCost _ _) sound.2.2.1)
  · cases h; simp [alloc.vec.Vec.new]

theorem file_grown {s : Schema} {f : descriptor.schema.File} {a w} (sound : Sound f) (h : FileResource s a f (.Ok w)) : Grown a 16777216 w := by
  obtain ⟨defs, declared, run⟩ := Then.ok h
  have count := definitions_count sound declared
  obtain ⟨l, u, g, g'⟩ := offers_grown run
  exact ⟨l, u, by omega, by omega⟩

/-! ## Reading them -/

theorem then_of_unique {P : Ans α → Prop} {Q : α → Ans β → Prop} {a} (h : ∀ r, P r ↔ r = .Ok a) :
    Then P Q = Q a := by
  funext o; apply propext; constructor
  · rintro (⟨a', p, q⟩ | ⟨e, p, h'⟩)
    · cases (h _).mp p; exact q
    · cases (h _).mp p
  · intro q; exact .inl ⟨a, (h _).mpr rfl, q⟩

theorem then_ok_state {P : Ans α → Prop} : Then P (fun a => Ok a) = P := by
  funext o; apply propext
  cases o with
  | Ok a => simp [Then, Ok]
  | Err e => simp [Then, Ok]

/-- A declaration can be of no use here without invalidating the API. -/
theorem offer_gives (t : Str) (a : KnownTypes) {v : Record} (fit : Fit v) (room : Roomy a 1) :
    ∃ w, descriptor.register.Available.add a t v = .ok w ∧ ∀ o, Offer t a v o ↔ Ok w o := by
  obtain ⟨d, _, run, rfl, uniq⟩ := resource_gives t fit false
  unfold Offer descriptor.register.Available.add
  simp only [uniq, exists_eq_left, run, bind_ok]
  cases d with
  | Ok r =>
    obtain ⟨w, run, law⟩ := define_exact a r room.resources room.disputed
    exact ⟨w, run, fun o => ⟨fun ⟨w', h, e⟩ => h.unique law ▸ e, fun e => ⟨w, law, e⟩⟩⟩
  | Err _ =>
    obtain ⟨name, _, read, rfl, uniq⟩ := string_gives v (tag 1)
    simp only [descriptor.register.Available.dispute, uniq, exists_eq_left]
    rw [show descriptor.record.Record.string v ⟨1, by decide⟩ = _ from read, bind_ok]
    cases name with
    | Err _ => exact ⟨a, rfl, fun _ => Iff.rfl⟩
    | Ok name =>
      obtain ⟨w, run, law⟩ := dispute_exact a name room.own room.disputed
      exact ⟨w, by simp only [run, bind_ok], fun o => ⟨fun ⟨w', h, e⟩ => h.unique law ▸ e, fun e => ⟨w, law, e⟩⟩⟩

theorem offer_turn {V : γ → Ans KnownTypes → Prop} {xs : List α} (t : Str) (a : KnownTypes) {v : Record} (fit : Fit v) (room : Roomy a 1) :
    Gives (Turned V xs) (do
      let w ← descriptor.register.Available.add a t v
      .ok (.cont (⟨xs⟩, w))) (Offer t a v) := by
  obtain ⟨w, run, law⟩ := offer_gives t a fit room
  exact known run ((ret .on).same law)

theorem messages_give {s : Schema} (linked : Ready s) (a : KnownTypes) (room : Roomy a s.messages.val.length) :
    Gives Settled (descriptor.register.Schema.add_message_resources s a) (Goes (MessageResource s) Ok a s.messages.val) := by
  refine known rfl (each (body := fun x => descriptor.register.Schema.add_message_resources_loop.body s.annotators x.1 x.2)
    (fun xs a => (∀ m ∈ xs, m.file.val < s.files.val.length) ∧ Roomy a xs.length)
    (fun _ _ => known rfl (ret (.done .ok))) (fun m ms a inv => ⟨?_, ?_⟩)
    s.messages.val _ ⟨linked.message_file, room⟩)
  · have placed := inv.1 m (by simp)
    have here := List.getElem?_eq_getElem placed
    have one : Roomy a 1 := inv.2.less (by simp)
    refine within_gives here ?_
    unfold ResourceOption
    refine known rfl (tries (annotation_gives here _ _ linked.resource) (fun v hv => ?_) (fun _ => ⟨_, rfl, .err .err⟩))
    cases v with
    | none => exact ret .on
    | some => exact offer_turn m.name a (annotation_fit hv) one
  · intro w st
    refine ⟨fun a ha => inv.1 a (by simp [ha]), Roomy.after (k := 1) ?_ (message_grown st)⟩
    have := inv.2; rwa [List.length_cons, Nat.add_comm] at this

theorem definitions_give {s : Schema} {f : descriptor.schema.File} (linked : Ready s) {i : Std.Usize} (here : s.files.val[i.val]? = some f) :
    Gives Eq (descriptor.register.Schema.file_resource_definitions s i) (FileDefinitions s f) := by
  obtain ⟨len, marks⟩ := linked.definitions
  have lt : i.val < s.annotators.definitions.val.length := len ▸ (List.getElem?_eq_some_iff.mp here).1
  refine known (ShapeBound.index_eq _ _ lt) (pick_iff ?_ (fun _ => known (index_known here) (kids_gives _ _)) fun _ => is_ok rfl)
  exact Iff.trans (by simp [Flagged, List.getElem?_eq_getElem lt]) (marks _ f here)

theorem file_give {s : Schema} (linked : Ready s) {i : Std.Usize} {f : descriptor.schema.File} (here : s.files.val[i.val]? = some f)
    (a : KnownTypes) (room : Roomy a 16777216) :
    Gives Settled (descriptor.register.Schema.add_file_resources_at s i a) (FileResource s a f) := by
  have sound := linked.sound f (List.mem_of_getElem? here)
  refine tries (definitions_give linked here) (fun defs declared => ?_) (fun _ => ⟨_, rfl, .err⟩)
  have count := definitions_count sound declared
  refine known rfl (known rfl ?_)
  have run : Gives (fun c o => o = .Ok c) (descriptor.register.Schema.add_file_resources_at_loop ⟨defs.val⟩ a (Str.ofBytes []))
      (Goes (Offer (Str.ofBytes [])) Ok a defs.val) :=
    each (body := fun x => descriptor.register.Schema.add_file_resources_at_loop.body (Str.ofBytes []) x.1 x.2)
      (fun xs a => (∀ x ∈ xs, Fit x) ∧ Roomy a xs.length) (fun _ _ => known rfl (ret (.done rfl)))
      (fun x xs a inv => by
        have all := inv.2
        rw [List.length_cons, Nat.add_comm] at all
        exact ⟨known rfl (offer_turn _ a (inv.1 x (by simp)) (all.less (Nat.le_add_right _ _))),
          fun w st => ⟨fun y hy => inv.1 y (by simp [hy]), all.after (offer_grown st)⟩⟩)
      defs.val a ⟨definitions_fit sound declared, room.less count⟩
  obtain ⟨c, _, e, rfl, only⟩ := run
  exact known e ⟨_, _, rfl, .ok, only⟩

theorem files_give {s : Schema} (linked : Ready s) (a : KnownTypes) (room : Roomy a (s.files.val.length * 16777216)) :
    Gives Settled (descriptor.register.Schema.add_file_resources s a) (Goes (FileResource s) Ok a s.files.val) := by
  refine indexed (body := fun x => descriptor.register.Schema.add_file_resources_loop.body s x.1 x.2)
    (V := Settled) (step := FileResource s) (stop := Ok) s.files Prod.mk
    (fun xs a => (∀ f ∈ xs, Sound f) ∧ Roomy a (xs.length * 16777216))
    (fun i eq a _ => ?_) (fun i j f xs a lt here next inv => ⟨?_, ?_⟩) a ⟨linked.sound, room⟩
  · have no : ¬ i < alloc.vec.Vec.len s.files := mt ShapeBound.below.mp (by omega)
    unfold descriptor.register.Schema.add_file_resources_loop.body
    simp only [ite_eq_right no]
    exact ret (.done .ok)
  · have yes : i < alloc.vec.Vec.len s.files := ShapeBound.below.mpr lt
    have all := inv.2
    rw [List.length_cons, Nat.succ_mul] at all
    unfold descriptor.register.Schema.add_file_resources_loop.body
    simp only [ite_eq_left yes]
    rw [← then_ok_state (P := FileResource s a f)]
    exact tries_state (file_give linked here a (all.less (Nat.le_add_left _ _)))
      (fun w _ => known rfl (known (advance_known i j next) (ret .on))) (fun e _ => ⟨_, rfl, .err .err⟩)
  · intro w st
    have all := inv.2
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm] at all
    exact ⟨fun g m => inv.1 g (List.mem_cons_of_mem _ m), all.after (file_grown (inv.1 f List.mem_cons_self) st)⟩

#print axioms messages_give
#print axioms files_give
end AuthzProof.SchemaRules
