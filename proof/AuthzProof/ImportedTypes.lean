module
public import AuthzProof.CombineReads
public import AuthzProof.SameList

/-! §4.2. A type from outside the API can be defined more than once, for example by the next version of its package, and the
    order of the files must not decide what it means. All definitions have to agree on the patterns, and those that give a plural
    on the plural. A type on which they do not agree is in dispute. The API's own packages settle what their types are, so other
    definitions of those are not compared. -/
@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.Grants (Tests)
open scoped Classical
set_option autoImplicit false
namespace AuthzProof.SchemaRules
open Gives

abbrev KnownTypes := descriptor.register.Available

def OfType (t : Str) (q : Resource) : Prop := q.resource_type = t

/-- One of the API's own packages defines the type. -/
def OwnType (a : KnownTypes) (t : Str) : Prop := ∃ q ∈ a.resources.val.take a.local.val, OfType t q

def Contradicts (known other : Resource) : Prop :=
  known.patterns ≠ other.patterns ∨ known.plural.bytes.val ≠ [] ∧ other.plural.bytes.val ≠ [] ∧ known.plural ≠ other.plural

/-- A definition on a message that is not yet known to have the type. -/
def Another (a : KnownTypes) (r : Resource) : Prop :=
  r.message.bytes.val ≠ [] ∧ ¬ ∃ q ∈ a.resources.val, OfType r.resource_type q ∧ q.message = r.message

/-- The definition `r` gives a plural to its type, which had none. -/
def NamesPlural (a : KnownTypes) (f r : Resource) : Prop :=
  ¬ OwnType a r.resource_type ∧ f.plural.bytes.val = [] ∧ r.plural.bytes.val ≠ []

/-- The type of `r` was first defined by `f`. -/
structure Redefined (a : KnownTypes) (f r : Resource) (w : KnownTypes) : Prop where
  own : w.local = a.local
  disputed : w.disputed.val = if ¬ OwnType a r.resource_type ∧ Contradicts f r ∧ r.resource_type ∉ a.disputed.val
    then a.disputed.val ++ [r.resource_type] else a.disputed.val
  resources : w.resources.val =
    (a.resources.val.map fun q => if NamesPlural a f r ∧ OfType r.resource_type q then {q with plural := r.plural} else q) ++
    if Another a r then [{r with plural := if NamesPlural a f r then r.plural else f.plural, patterns := f.patterns}] else []

/-- What is known once `r` is added to `a`. -/
def DefinedAs (a : KnownTypes) (r : Resource) (w : KnownTypes) : Prop :=
  ∃ found, Scan.Lookup (OfType r.resource_type) a.resources.val found ∧ match found with
    | none => w.local = a.local ∧ w.disputed = a.disputed ∧ w.resources.val = a.resources.val ++ [r]
    | some f => Redefined a f r w

/-- What is known of the type `t` once something defines it in a way that is of no use here. No other definition agrees with that. -/
structure DisputedAs (a : KnownTypes) (t : Str) (w : KnownTypes) : Prop where
  own : w.local = a.local
  resources : w.resources = a.resources
  disputed : w.disputed.val = if ¬ OwnType a t ∧ t ∉ a.disputed.val then a.disputed.val ++ [t] else a.disputed.val

theorem types_ext {a b : KnownTypes} (l : a.local = b.local) (d : a.disputed.val = b.disputed.val) (r : a.resources.val = b.resources.val) : a = b := by
  obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := b
  cases l; cases Slice.val_inj d; cases Slice.val_inj r; rfl

theorem DefinedAs.unique {a r w w'} (h : DefinedAs a r w) (k : DefinedAs a r w') : w = w' := by
  obtain ⟨f, look, h⟩ := h
  obtain ⟨f', look', k⟩ := k
  cases look.unique look'
  cases f with
  | none => exact types_ext (h.1.trans k.1.symm) (congrArg Slice.val (h.2.1.trans k.2.1.symm)) (h.2.2.trans k.2.2.symm)
  | some f => exact types_ext (h.own.trans k.own.symm) (h.disputed.trans k.disputed.symm) (h.resources.trans k.resources.symm)

theorem DisputedAs.unique {a t w w'} (h : DisputedAs a t w) (k : DisputedAs a t w') : w = w' :=
  types_ext (h.own.trans k.own.symm) (h.disputed.trans k.disputed.symm) (congrArg Slice.val (h.resources.trans k.resources.symm))

private theorem contradicts (f r : Resource) : Tests (descriptor.register.contradicts f r) (Contradicts f r) := by
  obtain ⟨b, run, same⟩ := Comparison.patterns f.patterns r.patterns
  simp only [descriptor.register.contradicts, alloc.vec.Vec.deref_eq, run, bind_ok, textIsEmpty, Comparison.text_ne]
  cases b with
  | false => exact Comparison.yes ⟨fun _ => .inl fun e => Bool.false_ne_true (same.mpr e), fun _ => rfl⟩
  | true =>
    have e := same.mp rfl
    by_cases p : f.plural.bytes.val = [] <;> by_cases q : r.plural.bytes.val = []
    all_goals simp [p, q, Contradicts, e, Tests]
    exact Classical.em _

/-- A loop that looks at each entry in turn, from a cursor to the end. -/
private theorem cursor {σ δ γ : Type} {body : δ → Result (ControlFlow δ γ)} (pack : σ → Std.Usize → δ) (len : Nat) (fits : len < UScalarTy.Usize.size)
    (Inv : σ → Nat → Prop) (step : ∀ s (i j : Std.Usize), i.val < len → j.val = i.val + 1 → Inv s i.val →
      ∃ s', body (pack s i) = .ok (.cont (pack s' j)) ∧ Inv s' j.val)
    (s : σ) (i : Std.Usize) (le : i.val ≤ len) (inv : Inv s i.val) :
    ∃ s' n, n.val = len ∧ Inv s' len ∧ ∀ c, body (pack s' n) = .ok (.done c) → Runs body (pack s i) (len - i.val + 1) (.ok c) := by
  generalize k : len - i.val = n
  induction n generalizing s i with
  | zero => exact ⟨s, i, by omega, (by omega : i.val = len) ▸ inv, fun c h => .done h⟩
  | succ n ih =>
    obtain ⟨s', run, keep⟩ := step s i ⟨i.val + 1, by omega⟩ (by omega) rfl inv
    obtain ⟨t, m, e, last, rest⟩ := ih s' ⟨i.val + 1, by omega⟩ (by dsimp only; omega) keep (by dsimp only; omega)
    exact ⟨t, m, e, last, fun c h => .cont run (rest c h)⟩

private structure Seen (a : KnownTypes) (r : Resource) (n : Nat) (first : Option Std.Usize) (listed : Bool) : Prop where
  none : first = none → ∀ q ∈ a.resources.val.take n, ¬ OfType r.resource_type q
  some : ∀ i, first = some i → i.val < n ∧ (∃ f, a.resources.val[i.val]? = some f ∧ OfType r.resource_type f) ∧
    ∀ q ∈ a.resources.val.take i.val, ¬ OfType r.resource_type q
  listed : listed = true ↔ ∃ q ∈ a.resources.val.take n, OfType r.resource_type q ∧ q.message = r.message

private theorem search_step (a : KnownTypes) (r : Resource) (s : Option Std.Usize × Bool) (i j : Std.Usize) (lt : i.val < a.resources.val.length)
    (next : j.val = i.val + 1) (seen : Seen a r i.val s.1 s.2) :
    ∃ s' : Option Std.Usize × Bool, descriptor.register.Available.define_loop.body a r s.1 s.2 i = .ok (.cont (s'.1, s'.2, j)) ∧ Seen a r j.val s'.1 s'.2 := by
  obtain ⟨first, listed⟩ := s
  dsimp only at seen ⊢
  have more : i < alloc.vec.Vec.len a.resources := ShapeBound.below.mpr lt
  have here := List.getElem?_eq_getElem lt
  have grow : a.resources.val.take j.val = a.resources.val.take i.val ++ [a.resources.val[i.val]] := by
    rw [next, List.take_add_one, here]; rfl
  have within (P : Resource → Prop) : (∃ q ∈ a.resources.val.take j.val, P q) ↔ (∃ q ∈ a.resources.val.take i.val, P q) ∨ P a.resources.val[i.val] := by
    rw [grow]
    simp only [List.mem_append, List.mem_singleton]
    exact ⟨fun ⟨q, m, p⟩ => m.elim (fun m => .inl ⟨q, m, p⟩) fun e => .inr (e ▸ p),
      fun h => h.elim (fun ⟨q, m, p⟩ => ⟨q, .inl m, p⟩) fun p => ⟨_, .inr rfl, p⟩⟩
  simp only [descriptor.register.Available.define_loop.body, more, ite_true, index_known here, Lookup.equal, bind_ok, advance_known i j next, decide_eq_true_eq]
  by_cases hit : a.resources.val[i.val].resource_type = r.resource_type
  · by_cases same : a.resources.val[i.val].message = r.message
    all_goals
      cases first with
      | none =>
        refine ⟨(some i, _), by simp [hit, same]; rfl, ⟨nofun, fun k e => ?_, ?_⟩⟩
        · cases e; exact ⟨by omega, ⟨_, here, hit⟩, seen.none rfl⟩
        · rw [within, ← seen.listed]; simp [OfType, hit, same]
      | some k =>
        obtain ⟨le, at_, new⟩ := seen.some k rfl
        refine ⟨(some k, _), by simp [hit, same]; rfl, ⟨nofun, fun k' e => ?_, ?_⟩⟩
        · cases e; exact ⟨by omega, at_, new⟩
        · rw [within, ← seen.listed]; simp [OfType, hit, same]
  · refine ⟨(first, listed), by simp [hit], ⟨fun e q mem => ?_, fun k e => ?_, ?_⟩⟩
    · rw [grow] at mem
      rcases List.mem_append.mp mem with old | last
      · exact seen.none e q old
      · cases List.mem_singleton.mp last; exact hit
    · obtain ⟨le, rest⟩ := seen.some k e; exact ⟨by omega, rest⟩
    · rw [within, seen.listed]; simp [OfType, hit]

private theorem search (a : KnownTypes) (r : Resource) : ∃ first listed, descriptor.register.Available.define_loop a r none false ⟨0, by decide⟩ =
    .ok (a.resources, a.local, a.disputed, r, first, listed) ∧ Seen a r a.resources.val.length first listed := by
  obtain ⟨⟨first, listed⟩, n, at_, seen, run⟩ := cursor (body := fun x : Option Std.Usize × Bool × Std.Usize =>
      descriptor.register.Available.define_loop.body a r x.1 x.2.1 x.2.2) (fun s i => (s.1, s.2, i)) a.resources.val.length a.resources.bound
    (fun s n => Seen a r n s.1 s.2) (search_step a r) (none, false) ⟨0, by decide⟩ (Nat.zero_le _) ⟨fun _ => by simp, nofun, by simp⟩
  refine ⟨first, listed, (run _ ?_).iterate_eq ?_, seen⟩
  · have stop : ¬ n < alloc.vec.Vec.len a.resources := mt ShapeBound.below.mp (by omega)
    simp only [descriptor.register.Available.define_loop.body, stop, ite_false]
  · have := a.resources.bound
    change _ - 0 + 1 ≤ UScalarTy.Usize.size - 0; omega

private theorem give_plural (a : KnownTypes) (r : Resource) (i : Std.Usize) (le : i.val ≤ a.resources.val.length)
    (new : ∀ q ∈ a.resources.val.take i.val, ¬ OfType r.resource_type q) :
    ∃ w, descriptor.register.Available.name_plural a i r = .ok w ∧ w.local = a.local ∧ w.disputed = a.disputed ∧
      w.resources.val = a.resources.val.map fun q => if q.resource_type = r.resource_type then {q with plural := r.plural} else q := by
  let give := fun q : Resource => if q.resource_type = r.resource_type then {q with plural := r.plural} else q
  let Inv := fun (w : KnownTypes) (n : Nat) => w.local = a.local ∧ w.disputed = a.disputed ∧
    w.resources.val = (a.resources.val.take n).map give ++ a.resources.val.drop n
  have start : Inv a i.val := by
    refine ⟨rfl, rfl, ?_⟩
    have same : (a.resources.val.take i.val).map give = a.resources.val.take i.val :=
      (List.map_congr_left fun q m => ite_eq_right (new q m)).trans (List.map_id' _)
    rw [same, List.take_append_drop]
  have step (s : KnownTypes) (i j : Std.Usize) (lt : i.val < a.resources.val.length) (next : j.val = i.val + 1) (inv : Inv s i.val) :
      ∃ s', descriptor.register.Available.name_plural_loop.body r s i = .ok (.cont (s', j)) ∧ Inv s' j.val := by
    obtain ⟨own, disputed, all⟩ := inv
    have here := List.getElem?_eq_getElem lt
    have size : ((a.resources.val.take i.val).map give).length = i.val := by simp; omega
    rw [List.drop_eq_getElem_cons lt] at all
    have now : s.resources.val[i.val]? = some a.resources.val[i.val] := by
      rw [all, List.getElem?_append_right (Nat.le_of_eq size), size, Nat.sub_self]; rfl
    obtain ⟨lt', at_⟩ := List.getElem?_eq_some_iff.mp now
    have more : i < alloc.vec.Vec.len s.resources := ShapeBound.below.mpr lt'
    have shown : give a.resources.val[i.val] = if a.resources.val[i.val].resource_type = r.resource_type then
      {a.resources.val[i.val] with plural := r.plural} else a.resources.val[i.val] := rfl
    have grow : (a.resources.val.take j.val).map give ++ a.resources.val.drop j.val =
        (a.resources.val.take i.val).map give ++ give a.resources.val[i.val] :: a.resources.val.drop (i.val + 1) := by
      rw [next, List.take_add_one, here, List.map_append, List.append_assoc]; rfl
    simp only [descriptor.register.Available.name_plural_loop.body, more, ite_true, index_known now, bind_ok, Lookup.equal, textClone,
      alloc.vec.Vec.index_mut_usize_eq, alloc.vec.Vec.deref_eq, Slice.index_mut_usize_of_lt _ _ lt', at_, advance_known i j next, decide_eq_true_eq]
    by_cases hit : a.resources.val[i.val].resource_type = r.resource_type
    · refine ⟨{s with resources := s.resources.set i {a.resources.val[i.val] with plural := r.plural}}, by simp [hit], own, disputed, ?_⟩
      rw [grow, Slice.set_val, all, List.set_append_right _ _ (Nat.le_of_eq size), size, Nat.sub_self, shown, ite_eq_left hit]; rfl
    · refine ⟨s, by simp [hit], own, disputed, ?_⟩
      rw [grow, all, shown, ite_eq_right hit]
  obtain ⟨w, n, at_, ⟨own, disputed, all⟩, run⟩ := cursor (body := fun x : KnownTypes × Std.Usize =>
      descriptor.register.Available.name_plural_loop.body r x.1 x.2) Prod.mk a.resources.val.length a.resources.bound Inv step a i le start
  rw [List.take_length, List.drop_length, List.append_nil] at all
  have len : w.resources.val.length = a.resources.val.length := by rw [all, List.length_map]
  have stop : ¬ n < alloc.vec.Vec.len w.resources := mt ShapeBound.below.mp (by omega)
  have done : descriptor.register.Available.name_plural_loop a r i = .ok (w.resources, w.local, w.disputed) :=
    (run _ (by simp only [descriptor.register.Available.name_plural_loop.body, stop, ite_false])).iterate_eq (by
      have := a.resources.bound
      change _ ≤ UScalarTy.Usize.size - i.val; omega)
  exact ⟨w, by unfold descriptor.register.Available.name_plural; rw [done]; rfl, own, disputed, all⟩

private theorem compared (a : KnownTypes) (f r : Resource) (i : Std.Usize) (here : a.resources.val[i.val]? = some f)
    (new : ∀ q ∈ a.resources.val.take i.val, ¬ OfType r.resource_type q) (room : a.disputed.val.length + 1 < UScalarTy.Usize.size) :
    ∃ w, descriptor.register.Available.compare a i r = .ok w ∧ w.local = a.local ∧
      (w.disputed.val = if Contradicts f r ∧ r.resource_type ∉ a.disputed.val then a.disputed.val ++ [r.resource_type] else a.disputed.val) ∧
      w.resources.val = a.resources.val.map fun q =>
        if (f.plural.bytes.val = [] ∧ r.plural.bytes.val ≠ []) ∧ OfType r.resource_type q then {q with plural := r.plural} else q := by
  obtain ⟨b, run, differs⟩ := contradicts f r
  obtain ⟨_, v, push, spec⟩ := insert_gives a.disputed r.resource_type room
  let noted := if b = true then v else a.disputed
  have disputed : noted.val = if Contradicts f r ∧ r.resource_type ∉ a.disputed.val then a.disputed.val ++ [r.resource_type] else a.disputed.val := by
    cases b with
    | false => exact (ite_eq_right fun h => Bool.false_ne_true (differs.mpr h.1)).symm
    | true =>
      rcases spec with ⟨mem, _, rfl⟩ | ⟨fresh, _, eq⟩
      · exact (ite_eq_right fun h => h.2 mem).symm
      · exact eq.trans (ite_eq_left ⟨differs.mp rfl, fresh⟩).symm
  simp only [descriptor.register.Available.compare, index_known here, bind_ok, run, textIsEmpty]
  by_cases p : f.plural.bytes.val = [] <;> by_cases q : r.plural.bytes.val = []
  case neg =>
    obtain ⟨w, named, own, same, all⟩ := give_plural {a with disputed := noted} r i (Nat.le_of_lt (List.getElem?_eq_some_iff.mp here).1) new
    exact ⟨w, by cases b <;> simpa [p, q, push, noted] using named, own, by rw [same]; exact disputed, by rw [all]; simp [p, q, OfType]⟩
  all_goals exact ⟨{a with disputed := noted}, by cases b <;> simp [p, q, push, noted], rfl, disputed, by simp [p, q]⟩

/-- **A definition is read as §4.2 says**, whatever is known before it. -/
theorem define_exact (a : KnownTypes) (r : Resource) (more : a.resources.val.length + 1 < UScalarTy.Usize.size)
    (room : a.disputed.val.length + 1 < UScalarTy.Usize.size) :
    ∃ w, descriptor.register.Available.define a r = .ok w ∧ DefinedAs a r w := by
  obtain ⟨first, listed, run, seen⟩ := search a r
  simp only [descriptor.register.Available.define, run, bind_ok]
  cases first with
  | none =>
    obtain ⟨w, push⟩ : ∃ w, alloc.vec.Vec.push a.resources r = .ok w := ⟨_, alloc.vec.Vec.push_of_lt _ _ more⟩
    have none_ := seen.none rfl
    rw [List.take_length] at none_
    exact ⟨{a with resources := w}, by simp only [push, bind_ok], none, none_, rfl, rfl, alloc.vec.Vec.push_eq_ok_iff.mp push⟩
  | some i =>
    obtain ⟨lt, ⟨f, here, type⟩, new⟩ := seen.some i rfl
    have own : i ≥ a.local ↔ ¬ OwnType a r.resource_type := by
      refine ⟨fun le ⟨q, mem, t⟩ => new q (List.take_subset_take_left _ (show a.local.val ≤ i.val from le) mem) t, fun no => ?_⟩
      refine Classical.byContradiction fun h => no ⟨f, List.mem_of_getElem? (i := i.val) ?_, type⟩
      rw [List.getElem?_take_of_lt (show i.val < a.local.val from Nat.lt_of_not_le h)]; exact here
    have look : Scan.Lookup (OfType r.resource_type) a.resources.val (some f) := by
      obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.mp here
      exact ⟨type, _, _, (List.take_append_drop i.val _).symm.trans (by rw [List.drop_eq_getElem_cons lt, e]), new⟩
    have settled : ∃ b, (if i ≥ a.local then descriptor.register.Available.compare a i r else .ok a) = .ok b ∧ b.local = a.local ∧
        (b.disputed.val = if ¬ OwnType a r.resource_type ∧ Contradicts f r ∧ r.resource_type ∉ a.disputed.val
          then a.disputed.val ++ [r.resource_type] else a.disputed.val) ∧
        b.resources.val = a.resources.val.map fun q => if NamesPlural a f r ∧ OfType r.resource_type q then {q with plural := r.plural} else q := by
      by_cases h : i ≥ a.local
      · obtain ⟨b, run, l, d, q⟩ := compared a f r i here new room
        have h' := own.mp h
        exact ⟨b, by rw [ite_eq_left h]; exact run, l, by rw [d]; simp [h'], by rw [q]; simp [NamesPlural, h']⟩
      · have h' := mt own.mpr h
        exact ⟨a, ite_eq_right h, rfl, by simp [h'], by simp [NamesPlural, h']⟩
    obtain ⟨b, same, l, d, q⟩ := settled
    have there : b.resources.val[i.val]? = some {f with plural := if NamesPlural a f r then r.plural else f.plural} := by
      rw [q, List.getElem?_map, here]
      by_cases n : NamesPlural a f r <;> simp [n, type]
    have named : (listed = true ∨ r.message.bytes.val = []) ↔ ¬ Another a r := by
      rw [seen.listed, List.take_length, Another]; grind
    let K := fun self1 : KnownTypes => (if listed = true then Result.ok self1 else do
      let b ← alloc.string.String.is_empty r.message
      if b = true then .ok self1 else do
        let r1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice descriptor.Resource) self1.resources i
        let s ← alloc.string.String.clone r1.plural
        let v2 ← alloc.vec.CloneVec.clone domain.Pattern.Insts.CoreCloneClone r1.patterns
        let v3 ← alloc.vec.Vec.push self1.resources {r with plural := s, patterns := v2}
        .ok ({self1 with resources := v3} : KnownTypes))
    have finish : ∃ w, K b = .ok w ∧ DefinedAs a r w := by
      by_cases old : listed = true ∨ r.message.bytes.val = []
      · refine ⟨b, ?_, some f, look, l, d, by rw [ite_eq_right (named.mp old), List.append_nil]; exact q⟩
        rcases old with h | h <;> simp only [K, h, textIsEmpty, bind_ok, decide_true, ite_true, ite_self]
      · have another : Another a r := Classical.byContradiction fun n => old (named.mpr n)
        rw [not_or] at old
        let last : Resource := {r with plural := if NamesPlural a f r then r.plural else f.plural, patterns := f.patterns}
        obtain ⟨v, push⟩ : ∃ v, alloc.vec.Vec.push b.resources last = .ok v :=
          ⟨_, alloc.vec.Vec.push_of_lt _ _ (by rw [q, List.length_map]; exact more)⟩
        have copy : alloc.vec.CloneVec.clone domain.Pattern.Insts.CoreCloneClone f.patterns = .ok f.patterns :=
          alloc.vec.CloneVec.clone_eq_self_iff.mpr fun p _ => CatalogReady.copyPattern p
        refine ⟨{b with resources := v}, ?_, some f, look, l, d, ?_⟩
        · simp only [K, old.1, old.2, ite_false, textIsEmpty, bind_ok, decide_false, Bool.false_eq_true, index_known there, textClone, copy]
          change (alloc.vec.Vec.push b.resources last >>= _) = _
          rw [push]; rfl
        · rw [ite_eq_left another, alloc.vec.Vec.push_eq_ok_iff.mp push, q]
    by_cases h : i ≥ a.local
    · rw [ite_eq_left h] at same
      simpa only [h, ite_true, same, bind_ok] using finish
    · rw [ite_eq_right h] at same
      cases same
      simpa only [h, ite_false] using finish

theorem define_iff (a : KnownTypes) (r : Resource) (more : a.resources.val.length + 1 < UScalarTy.Usize.size)
    (room : a.disputed.val.length + 1 < UScalarTy.Usize.size) (w : KnownTypes) :
    descriptor.register.Available.define a r = .ok w ↔ DefinedAs a r w := by
  obtain ⟨w', run, h⟩ := define_exact a r more room
  exact ⟨fun e => Result.ok.inj (run.symm.trans e) ▸ h, fun k => by rw [run, h.unique k]⟩

private theorem dispute_from (a : KnownTypes) (t : Str) (own : a.local.val ≤ a.resources.val.length)
    (room : a.disputed.val.length + 1 < UScalarTy.Usize.size) (n : Nat) (i : Std.Usize) (left : a.local.val - i.val = n) (le : i.val ≤ a.local.val)
    (new : ∀ q ∈ a.resources.val.take i.val, ¬ OfType t q) :
    ∃ w m, m ≤ n + 1 ∧ Runs (descriptor.register.Available.dispute_loop.body a t) i m (.ok (w.resources, w.local, w.disputed)) ∧ DisputedAs a t w := by
  induction n generalizing i with
  | zero =>
    have stop : ¬ i < a.local := fun lt => by have : i.val < a.local.val := lt; omega
    have at_ : i.val = a.local.val := by omega
    have no : ¬ OwnType a t := fun ⟨q, m, e⟩ => new q (at_ ▸ m) e
    obtain ⟨_, v, push, spec⟩ := insert_gives a.disputed t room
    refine ⟨{a with disputed := v}, 1, Nat.le_refl _, .done (by simp only [descriptor.register.Available.dispute_loop.body, stop, ite_false, push, bind_ok]), rfl, rfl, ?_⟩
    rcases spec with ⟨mem, _, rfl⟩ | ⟨fresh, _, eq⟩
    · exact (ite_eq_right fun h => h.2 mem).symm
    · exact eq.trans (ite_eq_left ⟨no, fresh⟩).symm
  | succ n ih =>
    have lt : i.val < a.local.val := by omega
    have more : i < a.local := lt
    have here := List.getElem?_eq_getElem (l := a.resources.val) (i := i.val) (by omega)
    let j : Std.Usize := ⟨i.val + 1, Nat.lt_of_le_of_lt (Nat.le_trans lt own) a.resources.bound⟩
    by_cases hit : a.resources.val[i.val].resource_type = t
    · refine ⟨a, 1, Nat.le_add_left _ _, .done (by simp [descriptor.register.Available.dispute_loop.body, more, index_known here, Lookup.equal, hit]), rfl, rfl, ?_⟩
      refine (ite_eq_right fun h => h.1 ⟨_, List.mem_of_getElem? (i := i.val) ?_, hit⟩).symm
      rw [List.getElem?_take_of_lt lt]; exact here
    · obtain ⟨w, m, few, rest, spec⟩ := ih j (by simp only [j]; omega) lt (fun q m => by
        rw [show j.val = i.val + 1 from rfl, List.take_add_one, here] at m
        rcases List.mem_append.mp m with old | last
        · exact new q old
        · cases List.mem_singleton.mp last; exact hit)
      exact ⟨w, m + 1, Nat.succ_le_succ few, .cont (by simp [descriptor.register.Available.dispute_loop.body, more, index_known here, Lookup.equal, hit, advance_known i j rfl]) rest, spec⟩

/-- **A definition that is of no use puts its type in dispute**, unless the API's own packages say what that is. -/
theorem dispute_exact (a : KnownTypes) (t : Str) (own : a.local.val ≤ a.resources.val.length) (room : a.disputed.val.length + 1 < UScalarTy.Usize.size) :
    ∃ w, descriptor.register.Available.dispute_loop a t ⟨0, by decide⟩ = .ok (w.resources, w.local, w.disputed) ∧ DisputedAs a t w := by
  obtain ⟨w, m, few, run, spec⟩ := dispute_from a t own room a.local.val ⟨0, by decide⟩ rfl (Nat.zero_le _) (by simp)
  have := a.resources.bound
  exact ⟨w, run.iterate_eq (by change _ ≤ UScalarTy.Usize.size - 0; omega), spec⟩

#print axioms define_iff
#print axioms dispute_exact

end AuthzProof.SchemaRules
