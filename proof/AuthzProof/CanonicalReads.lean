module
public import AuthzProof.Canonical

/-! The spelling of a catalog tells everything in it.

    Every number ends at a known byte and every list and text follows its
    length, so a reader who knows the texts so far knows where each part ends. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Canonical
open ContextProto (varint varint_tells)

/-- From the same book, equal spellings with anything after them come from equal parts. -/
def Shows {α β : Type} (f : α → Script) (part : α → β) : Prop :=
  ∀ x y b u v, (f x b).1 ++ u = (f y b).1 ++ v → part x = part y ∧ u = v ∧ (f x b).2 = (f y b).2

abbrev Tells {α : Type} (f : α → Script) : Prop := Shows f id

variable {α β γ : Type}

theorem Shows.inj {f : α → Script} {p : α → β} (h : Shows f p) (inj : ∀ x y, p x = p y → x = y) : Tells f :=
  fun x y b u v e => let ⟨a, r⟩ := h x y b u v e; ⟨inj x y a, r⟩

theorem Tells.at {f : α → Script} (h : Tells f) (p : β → α) : Shows (fun x => f (p x)) p := fun x y => h (p x) (p y)

theorem Shows.seq {f g : α → Script} {p : α → β} {q : α → γ} (hf : Shows f p) (hg : Shows g q) : Shows (fun x => f x ≫ g x) (fun x => (p x, q x)) := by
  intro x y b u v e
  simp only [Canonical.seq, List.append_assoc] at e ⊢
  obtain ⟨a, e, book⟩ := hf x y b _ _ e
  rw [book] at e ⊢
  obtain ⟨c, e, book⟩ := hg x y _ _ _ e
  exact ⟨by rw [a, c], e, book⟩

theorem tells_number : Tells number := fun _ _ _ _ _ e => let ⟨a, b⟩ := varint_tells e; ⟨a, b, rfl⟩

theorem tells_flag : Tells flag := (tells_number.at Bool.toNat).inj fun x y => by cases x <;> cases y <;> simp

theorem tells_text : Tells text := by
  intro x y b u v e
  simp only [text] at e ⊢
  by_cases hx : x ∈ b.texts <;> by_cases hy : y ∈ b.texts <;> simp only [hx, hy, ite_true, ite_false, List.append_assoc] at e ⊢
  · obtain ⟨i, e⟩ := varint_tells e
    have same : x = y := by
      have a := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)
      have b := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy)
      simp only [i] at a; exact a.symm.trans b
    exact ⟨same, e, trivial⟩
  · have := (varint_tells e).1; have := List.idxOf_lt_length_iff.mpr hx; omega
  · have := (varint_tells e).1; have := List.idxOf_lt_length_iff.mpr hy; omega
  · obtain ⟨size, e⟩ := varint_tells (varint_tells e).2
    obtain ⟨rfl, rfl⟩ := List.append_inj e size
    exact ⟨rfl, rfl, rfl⟩

theorem spelled_same {x y : Str} (h : x.bytes.val = y.bytes.val) : x = y := NameParse.str_ext h

theorem tells_word : Tells word := (tells_text.at _).inj fun _ _ => spelled_same

theorem tells_name : Tells name := ((tells_text.at _).seq (tells_text.at _)).inj fun x y h => by
  obtain ⟨a, b⟩ := Prod.mk.inj h
  rw [← cut x, ← cut y, a, b]

theorem tells_title : Tells title := (tells_name.at _).inj fun _ _ => spelled_same

/-- Two parts that start with different numbers are spelled apart. -/
theorem marks {m n : Nat} {f g : Script} {b u v} (h : ((number m ≫ f) b).1 ++ u = ((number n ≫ g) b).1 ++ v) : m = n ∧ (f b).1 ++ u = (g b).1 ++ v := by
  simp only [seq, number, List.append_assoc] at h; exact varint_tells h

theorem bare (n : Nat) (b : Book) : number n b = (number n ≫ skip) b := by simp [seq, skip, number]

theorem Tells.optional {f : α → Script} (h : Tells f) : Tells (Canonical.optional f) := by
  intro x y b u v e
  cases x <;> cases y <;> simp only [Canonical.optional, bare 0] at e
  · exact ⟨rfl, (marks e).2, rfl⟩
  · exact absurd (marks e).1 (by decide)
  · exact absurd (marks e).1 (by decide)
  · obtain ⟨a, e, book⟩ := h _ _ _ _ _ (marks e).2
    exact ⟨congrArg some a, e, book⟩

theorem Tells.each {f : α → Script} (h : Tells f) : ∀ (xs ys : List α), xs.length = ys.length → ∀ b u v,
    (Canonical.each f xs b).1 ++ u = (Canonical.each f ys b).1 ++ v → xs = ys ∧ u = v ∧ (Canonical.each f xs b).2 = (Canonical.each f ys b).2
  | [], [], _, _, _, _, e => ⟨rfl, e, rfl⟩
  | x :: xs, y :: ys, size, b, u, v, e => by
    simp only [Canonical.each, Canonical.seq, List.append_assoc] at e ⊢
    obtain ⟨a, e, book⟩ := h _ _ _ _ _ e
    cases a
    obtain ⟨rfl, e, book⟩ := Tells.each h xs ys (Nat.succ.inj size) _ _ _ e
    exact ⟨rfl, e, rfl⟩

theorem Tells.many {f : α → Script} (h : Tells f) : Tells (Canonical.many f) := by
  intro xs ys b u v e
  obtain ⟨size, e⟩ := marks e
  exact h.each xs ys size b u v e

theorem tells_permission : Tells permission :=
  ((tells_title.at _).seq ((tells_title.at _).seq ((tells_word.at _).seq ((tells_number.at _).seq (tells_flag.at _))))).inj fun x y h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨a, b, c, d, e⟩ := h
    have : x.class = y.class := by revert d; cases x.class <;> cases y.class <;> simp [access]
    cases x; cases y; simp_all

theorem tells_target : Tells target := by
  intro x y b u v e
  have one {x y : Str} (f : Str → descriptor.Target) {n b u v} (e : ((number n ≫ word x) b).1 ++ u = ((number n ≫ word y) b).1 ++ v) :
      f x = f y ∧ u = v ∧ ((number n ≫ word x) b).2 = ((number n ≫ word y) b).2 := by
    obtain ⟨a, r, _⟩ := tells_word _ _ _ _ _ (marks e).2
    cases a; exact ⟨rfl, r, rfl⟩
  cases x <;> cases y <;> simp only [target, bare 0] at e
  all_goals first
    | exact absurd (marks e).1 (by decide)
    | exact one _ e
    | exact ⟨rfl, (marks e).2, rfl⟩

theorem tells_place : Tells put_place :=
  ((tells_target.at _).seq ((tells_text.many.at _).seq ((tells_flag.at _).seq (tells_word.many.at _)))).inj fun x y h => by
    simp only [Prod.mk.injEq] at h; cases x; cases y; simp_all

theorem tells_rule : Tells put_rule :=
  ((tells_permission.at _).seq ((tells_place.at _).seq (tells_word.optional.at _))).inj fun x y h => by
    simp only [Prod.mk.injEq] at h; cases x; cases y; simp_all

private theorem opened {f : α → Script} {none_ : Option α → Script} (starts : α → Nat) (rest : α → Script) (h : Tells f)
    (off : none_ none = number 0) (on : ∀ x, none_ (some x) = f x) (mark : ∀ x, f x = number (starts x) ≫ rest x) (pos : ∀ x, starts x ≠ 0) : Tells none_ := by
  intro x y b u v e
  cases x <;> cases y <;> simp only [off, on, bare 0] at e
  · exact ⟨rfl, (marks e).2, by rw [off]⟩
  · rw [mark] at e; exact absurd (marks e).1.symm (pos _)
  · rw [mark] at e; exact absurd (marks e).1 (pos _)
  · obtain ⟨a, e, book⟩ := h _ _ _ _ _ e
    exact ⟨congrArg some a, e, by rw [on, on]; exact book⟩

private theorem tells_filled : Tells fun g : Group =>
    number (partly g.partly) ≫ word g.items ≫ optional put_place g.parent ≫ many word g.hoisted ≫ optional word g.item_id ≫ word g.all_failed := by
  have a : Shows (fun g : Group => number (partly g.partly)) (fun g => partly g.partly) := tells_number.at _
  have b : Shows (fun g : Group => word g.items) (·.items) := tells_word.at _
  have c : Shows (fun g : Group => optional put_place g.parent) (·.parent) := tells_place.optional.at _
  have d : Shows (fun g : Group => many word g.hoisted) (·.hoisted) := tells_word.many.at _
  have e : Shows (fun g : Group => optional word g.item_id) (·.item_id) := tells_word.optional.at _
  have f : Shows (fun g : Group => word g.all_failed) (·.all_failed) := tells_word.at _
  refine (a.seq (b.seq (c.seq (d.seq (e.seq f))))).inj fun x y h => ?_
  simp only [Prod.mk.injEq] at h
  obtain ⟨a, b, c, d, e, f⟩ := h
  have : x.partly = y.partly := by revert a; cases x.partly <;> cases y.partly <;> simp [partly]
  cases x; cases y
  simp only at this b c d e f
  subst this b c d e f; rfl

theorem tells_group : Tells put_group :=
  opened (fun g => partly g.partly) _ tells_filled rfl (fun _ => rfl) (fun _ => rfl) (fun x => by cases x.partly <;> simp [partly])

private theorem tells_spotted : Tells fun a : Spot => number (standard a.operation) ≫ title a.type ≫ put_place a.place := by
  have a : Shows (fun g : Spot => number (standard g.operation)) (fun g => standard g.operation) := tells_number.at _
  have b : Shows (fun g : Spot => title g.type) (·.type) := tells_title.at _
  have c : Shows (fun g : Spot => put_place g.place) (·.place) := tells_place.at _
  refine (a.seq (b.seq c)).inj fun x y h => ?_
  simp only [Prod.mk.injEq] at h
  obtain ⟨a, b, c⟩ := h
  have : x.operation = y.operation := by revert a; cases x.operation <;> cases y.operation <;> simp [standard]
  cases x; cases y
  simp only at this b c
  subst this b c; rfl

theorem tells_spot : Tells put_spot :=
  opened (fun g => standard g.operation) _ tells_spotted rfl (fun _ => rfl) (fun _ => rfl) (fun x => by cases x.operation <;> simp [standard])

theorem tells_member : Tells member :=
  ((tells_word.at _).seq ((tells_number.at _).seq ((tells_flag.at _).seq ((tells_flag.at _).seq ((tells_word.optional.at _).seq (tells_permission.optional.at _)))))).inj fun x y h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨_, a, _⟩ := h
    have : x.child = y.child := by
      revert a; cases x.child <;> cases y.child <;> simp
      exact fun e => UScalar.val_inj e
    cases x; cases y; simp_all

private theorem tells_written : Tells fun w : Body => number (write w.operation) ≫ flag w.upsert ≫ word w.body ≫ put_place w.place ≫ many (many member) w.messages := by
  have a : Shows (fun g : Body => number (write g.operation)) (fun g => write g.operation) := tells_number.at _
  have b : Shows (fun g : Body => flag g.upsert) (·.upsert) := tells_flag.at _
  have c : Shows (fun g : Body => word g.body) (·.body) := tells_word.at _
  have d : Shows (fun g : Body => put_place g.place) (·.place) := tells_place.at _
  have e : Shows (fun g : Body => many (many member) g.messages) (·.messages) := tells_member.many.many.at _
  refine (a.seq (b.seq (c.seq (d.seq e)))).inj fun x y h => ?_
  simp only [Prod.mk.injEq] at h
  obtain ⟨a, b, c, d, e⟩ := h
  have : x.operation = y.operation := by revert a; cases x.operation <;> cases y.operation <;> simp [write]
  cases x; cases y
  simp only at this b c d e
  subst this b c d e; rfl

theorem tells_body : Tells put_body :=
  opened (fun g => write g.operation) _ tells_written rfl (fun _ => rfl) (fun _ => rfl) (fun x => by cases x.operation <;> simp [write])

theorem tells_disposition : Tells disposition := by
  intro x y b u v e
  cases x <;> cases y <;> simp only [disposition, bare 0, bare 2, bare 3] at e
  all_goals first
    | exact absurd (marks e).1 (by decide)
    | exact ⟨rfl, (marks e).2, rfl⟩
    | (obtain ⟨a, r, _⟩ := tells_word _ _ _ _ _ (marks e).2; cases a; exact ⟨rfl, r, rfl⟩)

theorem tells_referred : Tells referred := by
  intro x y b u v e
  simp only [referred, Canonical.seq, reach, List.append_nil] at e
  obtain ⟨a, r, _⟩ := tells_title _ _ _ _ _ e
  cases a; exact ⟨rfl, r, rfl⟩

theorem tells_call : Tells put_call :=
  ((tells_title.at _).seq ((tells_referred.at _).seq ((tells_disposition.at _).seq ((tells_number.at _).seq ((tells_flag.at _).seq ((tells_rule.many.at _).seq
    ((tells_permission.optional.at _).seq ((tells_group.at _).seq ((tells_spot.at _).seq (tells_body.at _)))))))))).inj fun x y h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨_, _, _, a, _⟩ := h
    have : x.effect = y.effect := by revert a; cases x.effect <;> cases y.effect <;> simp [effect]
    cases x; cases y; simp_all

theorem tells_kind : Tells put_kind :=
  ((tells_title.at _).seq ((tells_word.at _).seq (tells_text.many.at _))).inj fun x y h => by
    simp only [Prod.mk.injEq] at h; cases x; cases y; simp_all

theorem tells_field : Tells put_field :=
  ((tells_word.at _).seq ((tells_word.at _).seq ((tells_number.at _).seq ((tells_number.at _).seq ((tells_number.at _).seq ((tells_word.optional.at _).seq
    (tells_referred.optional.at _))))))).inj fun x y h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨a, b, c, d, e, f, g⟩ := h
    have c := UScalar.val_inj c
    have d := UScalar.val_inj d
    have e : x.repeated = y.repeated ∧ x.explicit = y.explicit ∧ x.verify_utf8 = y.verify_utf8 ∧ x.delimited = y.delimited := by
      revert e
      cases x.repeated <;> cases x.explicit <;> cases x.verify_utf8 <;> cases x.delimited <;>
        cases y.repeated <;> cases y.explicit <;> cases y.verify_utf8 <;> cases y.delimited <;> simp
    cases x; cases y; simp_all

theorem tells_value : Tells put_value :=
  ((tells_word.at _).seq (tells_number.at _)).inj fun x y h => by
    obtain ⟨a, b⟩ := Prod.mk.inj h
    have half : IScalarTy.I32.half = 2147483648 := by decide
    have lx := x.2.bound; have ly := y.2.bound
    simp only [half] at lx ly
    exact Prod.ext a (IScalar.val_inj (by omega))

theorem tells_message : Tells fun x : Bool × Bytes × List Field => number (if x.1 then 2 else 1) ≫ name x.2.1 ≫ many put_field x.2.2 :=
  ((tells_number.at _).seq ((tells_name.at _).seq (tells_field.many.at _))).inj fun x y h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨a, b, c⟩ := h
    have : x.1 = y.1 := by revert a; cases x.1 <;> cases y.1 <;> simp
    exact Prod.ext this (Prod.ext b c)

theorem tells_enumeration : Tells fun x : Bool × Bytes × List (Str × Std.I32) => number (if x.1 then 4 else 3) ≫ name x.2.1 ≫ many put_value x.2.2 :=
  ((tells_number.at _).seq ((tells_name.at _).seq (tells_value.many.at _))).inj fun x y h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨a, b, c⟩ := h
    have : x.1 = y.1 := by revert a; cases x.1 <;> cases y.1 <;> simp
    exact Prod.ext this (Prod.ext b c)

theorem tells_definition : Tells fun x : Bytes × Definition => definition x.1 x.2 := by
  rintro ⟨n, x⟩ ⟨m, y⟩ b u v e
  have apart {i j : Nat} {f g : Script} (e : ((number i ≫ f) b).1 ++ u = ((number j ≫ g) b).1 ++ v) (ne : i ≠ j) : False := ne (marks e).1
  cases x with
  | message p f => cases y with
    | message q g => obtain ⟨a, r, book⟩ := tells_message (p, n, f) (q, m, g) b u v e; cases a; exact ⟨rfl, r, rfl⟩
    | enumeration q g => exact (apart e (by cases p <;> cases q <;> decide)).elim
    | missing => exact (apart e (by cases p <;> decide)).elim
  | enumeration p f => cases y with
    | message q g => exact (apart e (by cases p <;> cases q <;> decide)).elim
    | enumeration q g => obtain ⟨a, r, book⟩ := tells_enumeration (p, n, f) (q, m, g) b u v e; cases a; exact ⟨rfl, r, rfl⟩
    | missing => exact (apart e (by cases p <;> decide)).elim
  | missing => cases y with
    | message q g => exact (apart e (by cases q <;> decide)).elim
    | enumeration q g => exact (apart e (by cases q <;> decide)).elim
    | missing => obtain ⟨a, r, book⟩ := tells_name n m b u v (marks e).2; cases a; exact ⟨rfl, r, rfl⟩

/-- A definition starts with a mark, and zero is none. -/
theorem definition_marked (n : Bytes) (d : Definition) (b : Book) : ∃ mark rest, mark ≠ 0 ∧ (definition n d b).1 = varint mark ++ rest := by
  cases d with
  | message p f => exact ⟨if p then 2 else 1, _, by cases p <;> decide, rfl⟩
  | enumeration p f => exact ⟨if p then 4 else 3, _, by cases p <;> decide, rfl⟩
  | missing => exact ⟨5, _, by decide, rfl⟩

/-! A script only adds to the book. -/

def Grows (f : Script) : Prop := ∀ b, b.texts <+: (f b).2.texts ∧ b.types <+: (f b).2.types

theorem Grows.seq {f g : Script} (hf : Grows f) (hg : Grows g) : Grows (f ≫ g) := fun b =>
  ⟨(hf b).1.trans (hg _).1, (hf b).2.trans (hg _).2⟩

theorem grows_skip : Grows skip := fun _ => ⟨List.prefix_rfl, List.prefix_rfl⟩
theorem grows_number (n : Nat) : Grows (number n) := fun _ => ⟨List.prefix_rfl, List.prefix_rfl⟩

theorem grows_text (t : Bytes) : Grows (text t) := fun b => by
  unfold text; split
  · exact ⟨List.prefix_rfl, List.prefix_rfl⟩
  · exact ⟨List.prefix_append .., List.prefix_rfl⟩

theorem grows_reach (t : Bytes) : Grows (reach t) := fun b => by
  unfold reach; simp only; split
  · exact ⟨List.prefix_rfl, List.prefix_rfl⟩
  · exact ⟨List.prefix_rfl, List.prefix_append ..⟩

theorem grows_name (t : Bytes) : Grows (name t) := (grows_text _).seq (grows_text _)

theorem grows_optional {f : α → Script} (h : ∀ x, Grows (f x)) : ∀ x, Grows (optional f x)
  | none => grows_number 0
  | some x => (grows_number 1).seq (h x)

theorem grows_each {f : α → Script} (h : ∀ x, Grows (f x)) : ∀ xs, Grows (each f xs)
  | [] => grows_skip
  | x :: xs => (h x).seq (grows_each h xs)

theorem grows_many {f : α → Script} (h : ∀ x, Grows (f x)) (xs : List α) : Grows (many f xs) := (grows_number _).seq (grows_each h xs)

theorem grows_field (c : Field) : Grows (put_field c) :=
  (grows_text _).seq ((grows_text _).seq ((grows_number _).seq ((grows_number _).seq ((grows_number _).seq
    ((grows_optional (fun _ => grows_text _) _).seq (grows_optional (fun _ => (grows_name _).seq (grows_reach _)) _))))))

theorem grows_definition (n : Bytes) (d : Definition) : Grows (definition n d) := by
  cases d with
  | message p f => exact (grows_number _).seq ((grows_name _).seq (grows_many grows_field _))
  | enumeration p f => exact (grows_number _).seq ((grows_name _).seq (grows_many (fun _ => (grows_text _).seq (grows_number _)) _))
  | missing => exact (grows_number _).seq (grows_name _)

theorem Follows.keeps {d i b x c} (h : Follows d i b x c) : b.types <+: c.types := by
  induction h with
  | done => exact List.prefix_rfl
  | more _ _ ih => exact (grows_definition _ _ _).2.trans ih

/-- Both walks meet the same types, define them alike, and end at the same place. -/
theorem follows_tells {d d' : Bytes → Definition} {i b x c y c'} (h : Follows d i b x c) (g : Follows d' i b y c') {u v}
    (e : x ++ (varint 0 ++ u) = y ++ (varint 0 ++ v)) :
    x = y ∧ c = c' ∧ u = v ∧ ∀ j, i ≤ j → ∀ n, c.types[j]? = some n → d n = d' n := by
  induction h generalizing y with
  | @done i b all =>
    cases g with
    | done => exact ⟨rfl, rfl, (varint_tells (a := u) (b := v) e).2, fun j le n here => by have := (List.getElem?_eq_some_iff.mp here).1; omega⟩
    | @more _ _ n y _ here _ =>
      obtain ⟨mark, rest, ne, eq⟩ := definition_marked n (d' n) b
      rw [eq, List.nil_append, List.append_assoc, List.append_assoc] at e
      exact absurd (varint_tells e).1.symm ne
  | @more i b n x c here rest ih =>
    cases g with
    | done =>
      obtain ⟨mark, tail, ne, eq⟩ := definition_marked n (d n) c'
      rw [eq, List.nil_append, List.append_assoc, List.append_assoc] at e
      exact absurd (varint_tells e).1 ne
    | @more _ _ m y _ here' rest' =>
      rw [here] at here'; cases here'
      rw [List.append_assoc, List.append_assoc] at e
      obtain ⟨same, e, book⟩ := tells_definition (n, d n) (n, d' n) b _ _ e
      have same : d n = d' n := (Prod.mk.inj same).2
      rw [← same] at rest'
      obtain ⟨rfl, rfl, e, alike⟩ := ih rest' e
      refine ⟨by rw [same], rfl, e, fun j le k at_j => ?_⟩
      rcases Nat.lt_or_eq_of_le le with lt | rfl
      · exact alike j lt k at_j
      · have : k = n := by
          obtain ⟨more, eq⟩ := (grows_definition n (d n) b).2.trans rest.keeps
          rw [← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1, here] at at_j
          exact (Option.some.inj at_j).symm
        rw [this]; exact same

/-! ## The types of a request -/

/-- A type that a request can hold: an input, or the type of a field of such a type. -/
inductive Reached (c : descriptor.Catalog) : Bytes → Prop
  | input {m} (mem : m ∈ c.methods.val) : Reached c m.input.bytes.val
  | field {n p fs f t} (from_ : Reached c n) (here : define c.schema n = .message p fs) (mem : f ∈ fs) (type : f.type = some t) : Reached c t.bytes.val

/-- The names that a script can add to the book are among these. -/
def Within (f : Script) (P : Bytes → Prop) : Prop := ∀ b, ∀ n ∈ (f b).2.types, n ∈ b.types ∨ P n

theorem Within.seq {f g : Script} {P} (hf : Within f P) (hg : Within g P) : Within (f ≫ g) P := fun b n m =>
  (hg _ n m).elim (hf b n) .inr

theorem within_number {P} (n : Nat) : Within (number n) P := fun _ _ m => .inl m
theorem within_text {P} (t : Bytes) : Within (text t) P := fun b n m => .inl (by unfold text at m; split at m <;> exact m)
theorem within_name {P} (t : Bytes) : Within (name t) P := (within_text _).seq (within_text _)

theorem within_reach {P : Bytes → Prop} {t : Bytes} (h : P t) : Within (reach t) P := fun b n m => by
  unfold reach at m; simp only at m; split at m
  · exact .inl m
  · rcases List.mem_append.mp m with old | new
    · exact .inl old
    · rw [List.mem_singleton.mp new]; exact .inr h

theorem within_optional {P} {f : α → Script} : ∀ x, (∀ y, x = some y → Within (f y) P) → Within (optional f x) P
  | none, _ => within_number 0
  | some x, h => (within_number 1).seq (h x rfl)

theorem within_each {P} {f : α → Script} : ∀ xs, (∀ x ∈ xs, Within (f x) P) → Within (each f xs) P
  | [], _ => fun _ _ m => .inl m
  | x :: xs, h => (h x List.mem_cons_self).seq (within_each xs fun y m => h y (List.mem_cons_of_mem _ m))

theorem within_many {P} {f : α → Script} {xs : List α} (h : ∀ x ∈ xs, Within (f x) P) : Within (many f xs) P := (within_number _).seq (within_each xs h)

theorem within_permission {P} (p) : Within (permission p) P :=
  (within_name _).seq ((within_name _).seq ((within_text _).seq ((within_number _).seq (within_number _))))

theorem within_place {P} (p : Place) : Within (put_place p) P := by
  refine Within.seq ?_ ((within_many fun _ _ => within_text _).seq ((within_number _).seq (within_many fun _ _ => within_text _)))
  cases p.target with
  | Root => exact within_number _
  | _ => exact (within_number _).seq (within_text _)

theorem within_word {P} (x) : Within (optional word x) P := within_optional _ fun _ _ => within_text _

theorem within_call {P : Bytes → Prop} {m : Call} (h : P m.input.bytes.val) : Within (put_call m) P := by
  refine (within_name _).seq (((within_name _).seq (within_reach h)).seq (Within.seq ?_ ((within_number _).seq ((within_number _).seq
    ((within_many fun r _ => (within_permission _).seq ((within_place _).seq (within_word _))).seq
    ((within_optional _ fun _ _ => within_permission _).seq (Within.seq ?_ (Within.seq ?_ ?_))))))))
  · cases m.disposition with
    | HandlerPolicy => exact (within_number _).seq (within_text _)
    | _ => exact within_number _
  · cases m.batch with
    | none => exact within_number _
    | some g => exact (within_number _).seq ((within_text _).seq ((within_optional _ fun _ _ => within_place _).seq ((within_many fun _ _ => within_text _).seq ((within_word _).seq (within_text _)))))
  · cases m.address with
    | none => exact within_number _
    | some g => exact (within_number _).seq ((within_name _).seq (within_place _))
  · cases m.writer with
    | none => exact within_number _
    | some g => exact (within_number _).seq ((within_number _).seq ((within_text _).seq ((within_place _).seq (within_many fun _ _ => within_many fun _ _ =>
        (within_text _).seq ((within_number _).seq ((within_number _).seq ((within_number _).seq ((within_word _).seq (within_optional _ fun _ _ => within_permission _)))))))))

theorem within_definition {P : Bytes → Prop} {n : Bytes} {d : Definition} (h : ∀ p fs, d = .message p fs → ∀ f ∈ fs, ∀ t, f.type = some t → P t.bytes.val) :
    Within (definition n d) P := by
  cases d with
  | message p fs =>
    exact (within_number _).seq ((within_name _).seq (within_many fun f m => (within_text _).seq ((within_text _).seq ((within_number _).seq ((within_number _).seq ((within_number _).seq
      ((within_word _).seq (within_optional _ fun t e => (within_name _).seq (within_reach (h p fs rfl f m t e))))))))))
  | enumeration p f => exact (within_number _).seq ((within_name _).seq (within_many fun _ _ => (within_text _).seq (within_number _)))
  | missing => exact (within_number _).seq (within_name _)

/-- The script adds this name, or knows it already. -/
def Gets (f : Script) (n : Bytes) : Prop := ∀ b, n ∈ (f b).2.types

theorem gets_reach (t : Bytes) : Gets (reach t) t := fun b => by
  unfold reach; simp only; split
  · assumption
  · simp

theorem Gets.before {f g : Script} {n} (h : Gets f n) (hg : Grows g) : Gets (f ≫ g) n := fun b => (hg _).2.subset (h b)
theorem Gets.after {f g : Script} {n} (h : Gets g n) : Gets (f ≫ g) n := fun _ => h _

theorem gets_each {f : α → Script} {n} (grows : ∀ x, Grows (f x)) : ∀ {xs : List α} {x}, x ∈ xs → Gets (f x) n → Gets (each f xs) n
  | y :: ys, x, m, h => by
    rcases List.mem_cons.mp m with rfl | m
    · exact h.before (grows_each grows ys)
    · exact (gets_each grows m h).after

theorem gets_definition {n : Bytes} {p fs f t} (m : f ∈ fs) (type : f.type = some t) : Gets (definition n (.message p fs)) t.bytes.val := by
  refine Gets.after (Gets.after (Gets.after (gets_each grows_field m ?_)))
  unfold put_field
  rw [type]
  exact ((((((((gets_reach _).after).after).after).after).after).after).after).after

theorem grows_permission (p) : Grows (permission p) := (grows_name _).seq ((grows_name _).seq ((grows_text _).seq ((grows_number _).seq (grows_number _))))

theorem grows_place (p : Place) : Grows (put_place p) := by
  refine Grows.seq ?_ ((grows_many grows_text _).seq ((grows_number _).seq (grows_many (fun _ => grows_text _) _)))
  cases p.target with
  | Root => exact grows_number _
  | _ => exact (grows_number _).seq (grows_text _)

theorem grows_word (x) : Grows (optional word x) := grows_optional (fun _ => grows_text _) x

private theorem grows_rest (m : Call) : Grows (disposition m.disposition ≫ number (effect m.effect) ≫ flag m.streaming ≫ many put_rule m.rules ≫
    optional permission m.filter ≫ put_group m.batch ≫ put_spot m.address ≫ put_body m.writer) := by
  refine Grows.seq ?_ ((grows_number _).seq ((grows_number _).seq
    ((grows_many (fun r => (grows_permission _).seq ((grows_place _).seq (grows_word _))) _).seq
    ((grows_optional grows_permission _).seq (Grows.seq ?_ (Grows.seq ?_ ?_))))))
  · cases m.disposition with
    | HandlerPolicy => exact (grows_number _).seq (grows_text _)
    | _ => exact grows_number _
  · cases m.batch with
    | none => exact grows_number _
    | some g => exact (grows_number _).seq ((grows_text _).seq ((grows_optional grows_place _).seq ((grows_many (fun _ => grows_text _) _).seq ((grows_word _).seq (grows_text _)))))
  · cases m.address with
    | none => exact grows_number _
    | some g => exact (grows_number _).seq ((grows_name _).seq (grows_place _))
  · cases m.writer with
    | none => exact grows_number _
    | some g => exact (grows_number _).seq ((grows_number _).seq ((grows_text _).seq ((grows_place _).seq (grows_many (grows_many fun _ =>
        (grows_text _).seq ((grows_number _).seq ((grows_number _).seq ((grows_number _).seq ((grows_word _).seq (grows_optional grows_permission _)))))) _))))

theorem grows_call (m : Call) : Grows (put_call m) := (grows_name _).seq (((grows_name _).seq (grows_reach _)).seq (grows_rest m))

theorem gets_call (m : Call) : Gets (put_call m) m.input.bytes.val := Gets.after (((gets_reach _).after).before (grows_rest m))

/-- The types that a walk meets are closed under the types of their fields. -/
theorem Follows.closed {d i b x c} (h : Follows d i b x c) : ∀ j, i ≤ j → ∀ n, c.types[j]? = some n → ∀ p fs, d n = .message p fs → ∀ f ∈ fs, ∀ t, f.type = some t →
    t.bytes.val ∈ c.types := by
  induction h with
  | done all => intro j le n here; have := (List.getElem?_eq_some_iff.mp here).1; omega
  | @more i b n x c here rest ih =>
    intro j le k at_j p fs same f m t type
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact ih j lt k at_j p fs same f m t type
    · obtain ⟨more, eq⟩ := (grows_definition n (d n) b).2.trans rest.keeps
      rw [← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1, here] at at_j
      cases Option.some.inj at_j
      exact rest.keeps.subset (by rw [same]; exact gets_definition m type b)

theorem Follows.sound {d i b x c} {P : Bytes → Prop} (h : Follows d i b x c) (start : ∀ n ∈ b.types, P n)
    (leads : ∀ n, P n → ∀ p fs, d n = .message p fs → ∀ f ∈ fs, ∀ t, f.type = some t → P t.bytes.val) : ∀ n ∈ c.types, P n := by
  induction h with
  | done => exact start
  | @more i b n x c here rest ih =>
    refine ih fun k m => ?_
    rcases within_definition (leads n (start n (List.mem_of_getElem? here))) b k m with old | new
    · exact start k old
    · exact new

theorem Follows.alike {d d' i b x c} (h : Follows d i b x c) (same : ∀ n ∈ c.types, d n = d' n) : Follows d' i b x c := by
  induction h with
  | done all => exact .done all
  | @more i b n x c here rest ih =>
    have now := same n (((grows_definition n (d n) b).2.trans rest.keeps).subset (List.mem_of_getElem? here))
    have rest := ih same
    rw [now] at rest ⊢
    exact .more here rest

/-- What a client can tell of two catalogs: the same service, resources, methods and types of requests, in any order. -/
structure Same (a b : descriptor.Catalog) : Prop where
  service : a.service = b.service
  resources : (a.resources.val.map kind).Perm (b.resources.val.map kind)
  methods : (a.methods.val.map call).Perm (b.methods.val.map call)
  types : ∀ n, Reached a n → define a.schema n = define b.schema n
  every : Reached a any → (messages a.schema).Perm (messages b.schema)

private theorem met {c : descriptor.Catalog} {rs ms x b} (hm : Ordered (·.rpc.bytes.val) (c.methods.val.map call) ms)
    (h : Follows (define c.schema) 0 (interpretation c.service rs ms ⟨[], []⟩).2 x b) (n : Bytes) : n ∈ b.types ↔ Reached c n := by
  constructor
  · refine h.sound (P := Reached c) (fun n m => ?_) (fun n r p fs here f mem t type => r.field here mem type) n
    have : Within (interpretation c.service rs ms) (Reached c) :=
      (within_word _).seq ((within_many fun r _ => (within_name _).seq ((within_text _).seq (within_many fun _ _ => within_text _))).seq
        (within_many fun m mem => within_call (by
          obtain ⟨_, declared, rfl⟩ := List.mem_map.mp (hm.1.subset mem)
          exact .input declared)))
    exact (this _ n m).elim (fun h => nomatch h) id
  · intro r
    induction r with
    | @input m mem =>
      refine h.keeps.subset ?_
      have : call m ∈ ms := hm.1.symm.subset (List.mem_map_of_mem mem)
      exact Gets.after (Gets.after (Gets.after (gets_each grows_call this (gets_call _)))) _
    | field _ here mem type ih =>
      obtain ⟨j, lt, eq⟩ := List.getElem_of_mem ih
      exact h.closed j (Nat.zero_le _) _ (by rw [List.getElem?_eq_getElem lt, eq]) _ _ here _ mem _ type

/-- Two catalogs are spelled the same exactly when they say the same. -/
theorem canonical_iff {a b : descriptor.Catalog} {x y : Bytes} (h : Canonical a x) (g : Canonical b y) : x = y ↔ Same a b := by
  obtain ⟨rs, ms, ns, u, p, hr, hm, hn, hf, rfl⟩ := h
  obtain ⟨rs', ms', ns', v, q, gr, gm, gn, gf, rfl⟩ := g
  constructor
  · intro e
    obtain ⟨same, tail, _⟩ := (((tells_word.optional.at fun z : Option Str × List Kind × List Call => z.1).seq ((tells_kind.many.at fun z => z.2.1).seq (tells_call.many.at fun z => z.2.2))).inj
      fun _ _ => id) (a.service, rs, ms) (b.service, rs', ms') ⟨[], []⟩ _ _ e
    obtain ⟨service, rfl, rfl⟩ : a.service = b.service ∧ rs = rs' ∧ ms = ms' := by simpa using same
    rw [← service] at gf
    obtain ⟨rfl, rfl, final, alike⟩ := follows_tells hf gf (u := ((if any ∈ p.types then many name ns else skip) p).1) (v := ((if any ∈ q.types then many name ns' else skip) q).1) tail
    refine ⟨service, hr.1.symm.trans gr.1, hm.1.symm.trans gm.1, fun n r => ?_, fun r => ?_⟩
    · obtain ⟨j, lt, eq⟩ := List.getElem_of_mem ((met hm hf n).mpr r)
      exact alike j (Nat.zero_le _) n (by rw [List.getElem?_eq_getElem lt, eq])
    · simp only [(met hm hf any).mpr r, ite_true] at final
      obtain ⟨rfl, _⟩ := tells_name.many ns ns' p [] [] (by simpa using final)
      exact hn.1.symm.trans gn.1
  · intro same
    cases Ordered.unique hr ⟨gr.1.trans same.resources.symm, gr.2⟩
    cases Ordered.unique hm ⟨gm.1.trans same.methods.symm, gm.2⟩
    rw [← same.service] at gf ⊢
    obtain ⟨rfl, rfl⟩ := (hf.alike fun n m => same.types n ((met hm hf n).mp m)).unique gf
    by_cases r : any ∈ p.types
    · cases Ordered.unique hn ⟨gn.1.trans (same.every ((met hm hf any).mp r)).symm, gn.2⟩; rfl
    · simp only [ending, r, ite_false]

#print axioms canonical_iff
end AuthzProof.Canonical
