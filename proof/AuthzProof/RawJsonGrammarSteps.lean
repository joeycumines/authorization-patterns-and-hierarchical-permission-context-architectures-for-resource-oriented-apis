module
public import AuthzProof.RawJsonStack

/-! Single moves in the container grammar, with the rest of the document left open. -/

@[expose] public section
open Aeneas.Bounded authz

namespace AuthzProof.JsonRules

def Unreadable (limit : Nat) (part : Part) (depth : Nat) (l : Bytes) (ns : Nodes) : Prop :=
  ∀ rest after, ¬Parse limit part depth l ns rest after

theorem empty_leaf {v rest} (h : Leaf [] v rest) : False := by
  cases h with
  | string q => obtain ⟨_, _, e, _⟩ := q; cases e
  | number n _ => obtain ⟨_, _, _, sign, whole, _⟩ := n; cases sign; cases whole
  | null w | yes w | no w =>
    obtain ⟨w, spelled, e⟩ := w
    cases w <;> simp at spelled e

theorem no_value_empty {limit depth ns} : Unreadable limit .value depth [] ns := by
  intro rest after h
  cases h with
  | leaf h => exact empty_leaf h

theorem word_head {head : Nat} {word : List Nat} {b : Std.U8} {l rest}
    (h : Word (head :: word) (b :: l) rest) : b.val = head := by
  obtain ⟨w, cols, source⟩ := h
  cases w with
  | nil => simp at cols
  | cons x xs =>
    have e : b = x := (List.cons.inj source).1
    exact e ▸ (List.cons.inj cols).1

theorem number_head {b : Std.U8} {l rest} (h : Number (b :: l) rest) : b.val = 45 ∨ Digit b := by
  obtain ⟨a, _, _, sign, whole, _⟩ := h
  cases sign with
  | some p => exact .inl p
  | none _ =>
    cases whole with
    | zero z => exact .inr ⟨by omega, by omega⟩
    | more d => exact .inr d

theorem leaf_head {b : Std.U8} {l v rest} (h : Leaf (b :: l) v rest) :
    b.val = 34 ∨ b.val = 110 ∨ b.val = 116 ∨ b.val = 102 ∨ b.val = 45 ∨ Digit b := by
  cases h with
  | string q =>
    obtain ⟨_, _, source, mark, _⟩ := q
    exact .inl ((List.cons.inj source).1 ▸ mark)
  | null w => exact .inr (.inl (word_head w))
  | yes w => exact .inr (.inr (.inl (word_head w)))
  | no w => exact .inr (.inr (.inr (.inl (word_head w))))
  | number n _ => exact .inr (.inr (.inr (.inr (number_head n))))

theorem value_leaf_iff {limit depth b l ns rest after}
    (arr : b.val ≠ 91) (obj : b.val ≠ 123) :
    Parse limit .value depth (b :: l) ns rest after ↔
      ∃ v, Leaf (b :: l) v rest ∧ after = ns ++ [v] := by
  constructor
  · intro h
    cases h with
    | leaf h => exact ⟨_, h, rfl⟩
    | noItems | items | noMembers | members => contradiction
  · rintro ⟨v, h, rfl⟩
    exact .leaf h

theorem no_array_deep {limit depth b l ns} (arr : b.val = 91) (depthLimit : 64 ≤ depth) :
    Unreadable limit .value depth (b :: l) ns := by
  intro rest after h
  cases h with
  | leaf h => have := leaf_head h; unfold Digit at this; omega
  | noItems | items | noMembers | members => omega

theorem no_object_deep {limit depth b l ns} (obj : b.val = 123) (depthLimit : 64 ≤ depth) :
    Unreadable limit .value depth (b :: l) ns := by
  intro rest after h
  cases h with
  | leaf h => have := leaf_head h; unfold Digit at this; omega
  | noItems | items | noMembers | members => omega

theorem unwinds_unreadable {limit frames l ns root doc}
    (bad : Unreadable limit .value frames.length l ns) :
    ¬ Unwinds limit frames l ns true root doc :=
  fun ⟨_, _, reading, _⟩ => bad _ _ reading

theorem value_returns {limit frames l ns root doc m value}
    (found : ∀ rest after, Parse limit .value frames.length l ns rest after ↔ rest = m ∧ after = ns ++ [value]) :
    Unwinds limit frames l ns true root doc ↔ Returns limit frames m (ns ++ [value]) doc := by
  simp only [Unwinds, ite_true]
  constructor
  · rintro ⟨r, after, p, h⟩
    obtain ⟨rfl, rfl⟩ := (found r after).mp p
    exact h
  · intro h
    exact ⟨m, _, (found _ _).mpr ⟨rfl, rfl⟩, h⟩

theorem leaf_returns {limit frames b l ns root doc m value}
    (arr : b.val ≠ 91) (obj : b.val ≠ 123)
    (found : ∀ v rest, Leaf (b :: l) v rest ↔ v = value ∧ rest = m) :
    Unwinds limit frames (b :: l) ns true root doc ↔ Returns limit frames m (ns ++ [value]) doc := by
  apply value_returns
  intro rest after
  rw [value_leaf_iff arr obj]
  constructor
  · rintro ⟨v, h, rfl⟩
    obtain ⟨rfl, rfl⟩ := (found v rest).mp h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, (found _ _).mpr ⟨rfl, rfl⟩, rfl⟩

theorem no_object_name {limit depth b l ns} (obj : b.val = 123)
    (notClose : ∀ e t, trim l = e :: t → e.val ≠ 125)
    (notNamed : ∀ t rest, ¬Named (trim l) t rest) :
    Unreadable limit .value depth (b :: l) ns := by
  intro rest after h
  cases h with
  | leaf h => have := leaf_head h; unfold Digit at this; omega
  | noMembers _ _ tail close => exact (notClose _ _ tail close).elim
  | members _ _ named _ _ _ _ => exact notNamed _ _ named
  | noItems | items => omega

theorem no_items_at_zero {limit depth b l ns} (arr : b.val = 91) (zero : limit = 0)
    (notClose : ∀ e t, trim l = e :: t → e.val ≠ 93) :
    Unreadable limit .value depth (b :: l) ns := by
  intro rest after h
  cases h with
  | leaf h => have := leaf_head h; unfold Digit at this; omega
  | noItems _ _ tail close => exact (notClose _ _ tail close).elim
  | items | noMembers | members => omega

theorem value_no_items_iff {limit depth b l ns e tail rest after}
    (arr : b.val = 91) (deep : depth < 64) (space : trim l = e :: tail) (close : e.val = 93) :
    Parse limit .value depth (b :: l) ns rest after ↔
      rest = tail ∧ after = ns ++ [.Array (alloc.vec.Vec.new _)] := by
  constructor
  · intro h
    cases h with
    | leaf h => have := leaf_head h; unfold Digit at this; omega
    | noItems _ _ suffix done => rw [space] at suffix; cases suffix; exact ⟨rfl, rfl⟩
    | items _ _ _ no _ _ _ _ => exact (no e tail space close).elim
    | noMembers | members => omega
  · rintro ⟨rfl, rfl⟩
    exact .noItems arr deep space close

theorem value_no_members_iff {limit depth b l ns e tail rest after}
    (obj : b.val = 123) (deep : depth < 64) (space : trim l = e :: tail) (close : e.val = 125) :
    Parse limit .value depth (b :: l) ns rest after ↔
      rest = tail ∧ after = ns ++ [.Object (alloc.vec.Vec.new _)] := by
  constructor
  · intro h
    cases h with
    | leaf h => have := leaf_head h; unfold Digit at this; omega
    | noMembers _ _ suffix done => rw [space] at suffix; cases suffix; exact ⟨rfl, rfl⟩
    | members _ _ named _ _ _ _ =>
      obtain ⟨_, _, _, ⟨_, _, eq, mark, _⟩, _⟩ := named
      rw [space] at eq
      have := (List.cons.inj eq).1
      grind
    | noItems | items => omega
  · rintro ⟨rfl, rfl⟩
    exact .noMembers obj deep space close

theorem value_items_iff {limit frames b l ns doc root}
    (arr : b.val = 91) (deep : frames.length < 64) (positive : 0 < limit)
    (nonempty : ∀ e t, trim l = e :: t → e.val ≠ 93) :
    Unwinds limit frames (b :: l) ns true root doc ↔
      Unwinds limit (.Array (alloc.vec.Vec.new _) :: frames) (trim l) ns true root doc := by
  simp only [Unwinds, ite_true, List.length_cons]
  constructor
  · rintro ⟨rest, after, run, done⟩
    cases run with
    | items _ _ _ _ item first stored more =>
      exact ⟨_, _, item, .array first (by simpa using stored) more done⟩
    | noItems _ _ space close => exact (nonempty _ _ space close).elim
    | leaf h => have := leaf_head h; unfold Digit at this; omega
    | noMembers | members => omega
  · rintro ⟨m, after, item, more⟩
    cases more with
    | array first stored run done =>
      exact ⟨_, _, .items arr deep positive nonempty item first (by simpa using stored) run, done⟩

theorem value_members_iff {limit frames b l ns doc root name afterName}
    (obj : b.val = 123) (deep : frames.length < 64)
    (named : Named (trim l) name afterName)
    (names : ∀ key rest, Named (trim l) key rest → key = name ∧ rest = afterName) :
    Unwinds limit frames (b :: l) ns true root doc ↔
      Unwinds limit (.Object (alloc.vec.Vec.new _) (some name) :: frames) afterName ns true root doc := by
  simp only [Unwinds, ite_true, List.length_cons]
  constructor
  · rintro ⟨rest, after, run, done⟩
    cases run with
    | members _ _ found item first stored more =>
      obtain ⟨rfl, rfl⟩ := names _ _ found
      exact ⟨_, _, item, .object first (by simpa using stored) more done⟩
    | noMembers _ _ space close =>
      obtain ⟨_, _, _, ⟨_, _, eq, mark, _⟩, _⟩ := named
      rw [space] at eq
      have := congrArg UScalar.val (List.cons.inj eq).1
      omega
    | leaf h => have := leaf_head h; unfold Digit at this; omega
    | noItems | items => omega
  · rintro ⟨m, after, item, more⟩
    cases more with
    | object first stored run done =>
      exact ⟨_, _, .members obj deep named item first (by simpa using stored) run, done⟩

theorem close_items {limit frames l ns doc root b rest items}
    (space : trim l = b :: rest) (close : b.val = 93) :
    Unwinds limit (.Array items :: frames) l ns false root doc ↔
      Returns limit frames rest (ns ++ [.Array items]) doc := by
  simp only [Unwinds, Bool.false_eq_true, ite_false]
  constructor
  · rintro ⟨m, after, run, done⟩
    cases run with
    | lastItem suffix mark => rw [space] at suffix; cases suffix; exact done
    | nextItem suffix mark _ _ _ _ _ =>
      rw [space] at suffix
      have := congrArg UScalar.val (List.cons.inj suffix).1
      omega
  · intro done
    exact ⟨_, _, .lastItem space close, done⟩

theorem close_members {limit frames l ns doc root b rest members key}
    (space : trim l = b :: rest) (close : b.val = 125) :
    Unwinds limit (.Object members key :: frames) l ns false root doc ↔
      Returns limit frames rest (ns ++ [.Object members]) doc := by
  simp only [Unwinds, Bool.false_eq_true, ite_false]
  constructor
  · rintro ⟨m, after, run, done⟩
    cases run with
    | lastMember suffix mark => rw [space] at suffix; cases suffix; exact done
    | nextMember suffix mark _ _ _ _ _ _ =>
      rw [space] at suffix
      have := congrArg UScalar.val (List.cons.inj suffix).1
      omega
  · intro done
    exact ⟨_, _, .lastMember space close, done⟩

theorem comma_items {limit frames l ns doc root b rest items}
    (space : trim l = b :: rest) (comma : b.val = 44) (room : items.val.length < limit) :
    Unwinds limit (.Array items :: frames) l ns false root doc ↔
      Unwinds limit (.Array items :: frames) (trim rest) ns true root doc := by
  simp only [Unwinds, Bool.false_eq_true, ite_false, ite_true, List.length_cons]
  constructor
  · rintro ⟨m, after, run, done⟩
    cases run with
    | lastItem suffix mark =>
      rw [space] at suffix
      have := congrArg UScalar.val (List.cons.inj suffix).1
      omega
    | nextItem suffix _ _ item next push more =>
      rw [space] at suffix
      cases suffix
      exact ⟨_, _, item, .array next push more done⟩
  · rintro ⟨m, after, item, more⟩
    cases more with
    | array next push more done =>
      exact ⟨_, _, .nextItem space comma room item next push more, done⟩

theorem comma_members {limit frames l ns doc root b rest members previous name afterName}
    (space : trim l = b :: rest) (comma : b.val = 44) (room : members.val.length < 4096)
    (named : Named (trim rest) name afterName)
    (names : ∀ key rest', Named (trim rest) key rest' → key = name ∧ rest' = afterName) :
    Unwinds limit (.Object members previous :: frames) l ns false root doc ↔
      Unwinds limit (.Object members (some name) :: frames) afterName ns true root doc := by
  simp only [Unwinds, Bool.false_eq_true, ite_false, ite_true, List.length_cons]
  constructor
  · rintro ⟨m, after, run, done⟩
    cases run with
    | lastMember suffix mark =>
      rw [space] at suffix
      have := congrArg UScalar.val (List.cons.inj suffix).1
      omega
    | nextMember suffix _ _ found value next push more =>
      rw [space] at suffix
      cases suffix
      obtain ⟨rfl, rfl⟩ := names _ _ found
      exact ⟨_, _, value, .object next push more done⟩
  · rintro ⟨m, after, value, more⟩
    cases more with
    | object next push more done =>
      exact ⟨_, _, .nextMember space comma room named value next push more, done⟩

theorem wrong_array_tail {limit frames l ns doc root items}
    (noClose : ∀ b rest, trim l = b :: rest → b.val ≠ 93)
    (noNext : ∀ b rest, trim l = b :: rest → b.val = 44 → items.val.length < limit → False) :
    ¬Unwinds limit (.Array items :: frames) l ns false root doc := by
  rintro ⟨_, _, read, _⟩
  cases read with
  | lastItem s close => exact noClose _ _ s close
  | nextItem s comma room _ _ _ _ => exact noNext _ _ s comma room

theorem wrong_object_tail {limit frames l ns doc root members key}
    (noClose : ∀ b rest, trim l = b :: rest → b.val ≠ 125)
    (noNext : ∀ b rest, trim l = b :: rest → b.val = 44 → members.val.length < 4096 →
      ∀ key rest', ¬Named (trim rest) key rest') :
    ¬Unwinds limit (.Object members key :: frames) l ns false root doc := by
  rintro ⟨_, _, read, _⟩
  cases read with
  | lastMember s close => exact noClose _ _ s close
  | nextMember s comma room key _ _ _ _ => exact noNext _ _ s comma room _ _ key

end AuthzProof.JsonRules
