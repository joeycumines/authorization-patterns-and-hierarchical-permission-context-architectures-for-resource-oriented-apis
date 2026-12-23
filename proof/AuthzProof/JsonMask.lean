module
public import AuthzProof.JsonTime
public import AuthzProof.JsonDecimal
public import AuthzProof.ProtoJsonWalk

/-! A JSON field mask is a list of paths. Each path has one binary spelling, or none. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.JsonMask
open Triple JsonDigits JsonDecimal ProtoJson

abbrev Bytes := List Std.U8

/-! ## Paths -/

def Lower (b : Std.U8) : Prop := 97 ≤ b.val ∧ b.val ≤ 122
def Upper (b : Std.U8) : Prop := 65 ≤ b.val ∧ b.val ≤ 90
def NameByte (b : Std.U8) : Prop := Upper b ∨ Lower b ∨ (48 ≤ b.val ∧ b.val ≤ 57)

instance (b : Std.U8) : Decidable (Upper b) := inferInstanceAs (Decidable (_ ∧ _))

/-- An upper-case letter becomes an underscore and the lower-case letter. -/
def snakeByte (b : Std.U8) : Bytes :=
  if h : Upper b then [⟨95, by decide⟩, ⟨b.val + 32, by have := h.2; have := u8_size; omega⟩] else [b]

def snake (l : Bytes) : Bytes := l.flatMap snakeByte

/-- A camelCase name, `*`, or a map key between backticks, with its binary spelling. -/
inductive Segment : Bytes → Bytes → Prop
  | name {b t} (first : Lower b) (rest : ∀ x ∈ t, NameByte x) : Segment (b :: t) (snake (b :: t))
  | every {b} (star : b.val = 42) : Segment [b] [b]
  | key {a k z} (opens : a.val = 96) (inside : ∀ x ∈ k, x.val ≠ 96) (closes : z.val = 96) :
      Segment (a :: k ++ [z]) (a :: k ++ [z])

/-- Segments joined by dots. -/
inductive Path : Bytes → Bytes → Prop
  | last {s o} (one : Segment s o) : Path s o
  | more {s o r p dot} (one : Segment s o) (joined : dot.val = 46) (rest : Path r p) :
      Path (s ++ dot :: r) (o ++ dot :: p)

/-! ## Reading a path from left to right -/

abbrev State := request.json.MaskState

/-- What the bytes after a given state still have to spell. -/
inductive Rest : State → Bytes → Bytes → Prop
  | named {b l o} (h : Lower b) (rest : Rest .Name l o) : Rest .Start (b :: l) (b :: o)
  | star {b l o} (h : b.val = 42) (rest : Rest .Closed l o) : Rest .Start (b :: l) (b :: o)
  | opened {b l o} (h : b.val = 96) (rest : Rest .Quoted l o) : Rest .Start (b :: l) (b :: o)
  | nameEnd : Rest .Name [] []
  | nameDot {b l o} (h : b.val = 46) (rest : Rest .Start l o) : Rest .Name (b :: l) (b :: o)
  | nameByte {b l o} (h : NameByte b) (rest : Rest .Name l o) : Rest .Name (b :: l) (snakeByte b ++ o)
  | closedEnd : Rest .Closed [] []
  | closedDot {b l o} (h : b.val = 46) (rest : Rest .Start l o) : Rest .Closed (b :: l) (b :: o)
  | quotedEnd {b l o} (h : b.val = 96) (rest : Rest .Closed l o) : Rest .Quoted (b :: l) (b :: o)
  | quotedByte {b l o} (h : b.val ≠ 96) (rest : Rest .Quoted l o) : Rest .Quoted (b :: l) (b :: o)

theorem Rest.unique {s l o o'} (h : Rest s l o) (h' : Rest s l o') : o = o' := by
  induction h generalizing o' with
  | nameEnd => cases h'; rfl
  | closedEnd => cases h'; rfl
  | named h _ ih | star h _ ih | opened h _ ih | nameDot h _ ih | nameByte h _ ih | closedDot h _ ih
  | quotedEnd h _ ih | quotedByte h _ ih =>
    cases h' <;> first
      | (exfalso; (try simp only [Lower, Upper, NameByte] at *); omega)
      | exact congrArg _ (ih (by assumption))

theorem snake_append (a b : Bytes) : snake (a ++ b) = snake a ++ snake b := List.flatMap_append

theorem lower_snake {b} (h : Lower b) : snakeByte b = [b] := by
  rw [snakeByte, dite_eq_right]
  simp only [Lower, Upper] at *
  omega

private theorem names {t : Bytes} (all : ∀ x ∈ t, NameByte x) {l o} (rest : Rest .Name l o) :
    Rest .Name (t ++ l) (snake t ++ o) := by
  induction t with
  | nil => exact rest
  | cons b t ih =>
    have := Rest.nameByte (all b List.mem_cons_self) (ih fun x h => all x (List.mem_cons_of_mem _ h))
    simpa [snake] using this

private theorem quotes {k : Bytes} (all : ∀ x ∈ k, x.val ≠ 96) {l o} (rest : Rest .Quoted l o) :
    Rest .Quoted (k ++ l) (k ++ o) := by
  induction k with
  | nil => exact rest
  | cons b k ih => exact .quotedByte (all b List.mem_cons_self) (ih fun x h => all x (List.mem_cons_of_mem _ h))

/-- A segment leads to a state after which only a dot or the end may follow. -/
private theorem Segment.leads {s o} (h : Segment s o) {l p}
    (named : Rest .Name l p) (closed : Rest .Closed l p) : Rest .Start (s ++ l) (o ++ p) := by
  cases h with
  | @name b t first rest =>
    have := Rest.named first (names rest named)
    simpa [snake, lower_snake first] using this
  | every star => exact .star star closed
  | key opens inside closes =>
    have := Rest.opened opens (quotes inside (.quotedEnd closes closed))
    simpa using this

/-- What a state has already read of its segment. -/
private def Holds : State → Bytes → Bytes → Prop
  | .Start, l, o => Path l o
  | .Name, l, o => ∀ b t, Lower b → (∀ x ∈ t, NameByte x) → Path (b :: t ++ l) (snake (b :: t) ++ o)
  | .Quoted, l, o => ∀ a k, a.val = 96 → (∀ x ∈ k, x.val ≠ 96) → Path (a :: k ++ l) (a :: k ++ o)
  | .Closed, l, o => ∀ s p, Segment s p → Path (s ++ l) (p ++ o)

private theorem Rest.holds {s l o} (h : Rest s l o) : Holds s l o := by
  induction h with
  | @named b l o h _ ih =>
    have := ih b [] h (by simp)
    simpa [Holds, snake, lower_snake h] using this
  | star h _ ih => exact ih _ _ (.every h)
  | opened h _ ih => exact ih _ [] h (by simp)
  | nameEnd => intro b t first rest; simpa using Path.last (.name first rest)
  | nameDot h _ ih => intro b t first rest; exact .more (.name first rest) h ih
  | @nameByte x l o h _ ih =>
    intro b t first rest
    have := ih b (t ++ [x]) first (by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact rest y hy
      · exact List.mem_singleton.mp hy ▸ h)
    simpa [snake] using this
  | closedEnd => intro s p one; simpa using Path.last one
  | closedDot h _ ih => intro s p one; exact .more one h ih
  | @quotedEnd x l o h _ ih =>
    intro a k opens inside
    have := ih _ _ (.key opens inside h)
    simpa using this
  | @quotedByte x l o h _ ih =>
    intro a k opens inside
    have := ih a (k ++ [x]) opens (by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact inside y hy
      · exact List.mem_singleton.mp hy ▸ h)
    simpa using this

/-- The left-to-right reading is the grammar. -/
theorem path_iff {l o} : Path l o ↔ Rest .Start l o := by
  refine ⟨fun h => ?_, fun h => h.holds⟩
  induction h with
  | last one => simpa using one.leads .nameEnd .closedEnd
  | more one joined _ ih => exact one.leads (.nameDot joined ih) (.closedDot joined ih)

theorem Path.unique {l o o'} (h : Path l o) (h' : Path l o') : o = o' :=
  (path_iff.mp h).unique (path_iff.mp h')

/-! ## The generated steps -/

/-- One byte moves to the state that owes the rest, or no rest is possible. -/
def Steps (s : State) (b : Std.U8) (out : Bytes) : core.result.Result State wire.DecodeError → Bytes → Prop
  | .Ok t, out' => ∃ add, out' = out ++ add ∧ ∀ l o, Rest s (b :: l) o ↔ ∃ p, o = add ++ p ∧ Rest t l p
  | .Err e, _ => e = .InvalidMask ∧ ∀ l o, ¬ Rest s (b :: l) o

private theorem start_name {b : Std.U8} (h : Lower b) (l o) :
    Rest .Start (b :: l) o ↔ ∃ p, o = [b] ++ p ∧ Rest .Name l p := by
  constructor
  · intro r
    cases r <;> first
      | exact ⟨_, rfl, by assumption⟩
      | (exfalso; (try simp only [Lower] at *); omega)
  · rintro ⟨p, rfl, r⟩; exact .named h r

private theorem start_star {b : Std.U8} (h : b.val = 42) (l o) :
    Rest .Start (b :: l) o ↔ ∃ p, o = [b] ++ p ∧ Rest .Closed l p := by
  constructor
  · intro r
    cases r <;> first
      | exact ⟨_, rfl, by assumption⟩
      | (exfalso; (try simp only [Lower] at *); omega)
  · rintro ⟨p, rfl, r⟩; exact .star h r

private theorem start_quote {b : Std.U8} (h : b.val = 96) (l o) :
    Rest .Start (b :: l) o ↔ ∃ p, o = [b] ++ p ∧ Rest .Quoted l p := by
  constructor
  · intro r
    cases r <;> first
      | exact ⟨_, rfl, by assumption⟩
      | (exfalso; (try simp only [Lower] at *); omega)
  · rintro ⟨p, rfl, r⟩; exact .opened h r

private theorem start_no {b : Std.U8} (h : ¬ Lower b) (h' : b.val ≠ 42) (h'' : b.val ≠ 96) (l o) :
    ¬ Rest .Start (b :: l) o := by
  intro r; cases r <;> contradiction

private theorem name_dot {b : Std.U8} (h : b.val = 46) (l o) :
    Rest .Name (b :: l) o ↔ ∃ p, o = [b] ++ p ∧ Rest .Start l p := by
  constructor
  · intro r
    cases r <;> first
      | exact ⟨_, rfl, by assumption⟩
      | (exfalso; (try simp only [Lower, Upper, NameByte] at *); omega)
  · rintro ⟨p, rfl, r⟩; exact .nameDot h r

private theorem name_byte {b : Std.U8} (h : NameByte b) (l o) :
    Rest .Name (b :: l) o ↔ ∃ p, o = snakeByte b ++ p ∧ Rest .Name l p := by
  constructor
  · intro r
    cases r <;> first
      | exact ⟨_, rfl, by assumption⟩
      | (exfalso; (try simp only [Lower, Upper, NameByte] at *); omega)
  · rintro ⟨p, rfl, r⟩; exact .nameByte h r

private theorem name_no {b : Std.U8} (h : ¬ NameByte b) (h' : b.val ≠ 46) (l o) : ¬ Rest .Name (b :: l) o := by
  intro r; cases r <;> contradiction

private theorem closed_dot {b : Std.U8} (h : b.val = 46) (l o) :
    Rest .Closed (b :: l) o ↔ ∃ p, o = [b] ++ p ∧ Rest .Start l p := by
  constructor
  · intro r; cases r; exact ⟨_, rfl, by assumption⟩
  · rintro ⟨p, rfl, r⟩; exact .closedDot h r

private theorem closed_no {b : Std.U8} (h : b.val ≠ 46) (l o) : ¬ Rest .Closed (b :: l) o := by
  intro r; cases r; contradiction

private theorem quoted_end {b : Std.U8} (h : b.val = 96) (l o) :
    Rest .Quoted (b :: l) o ↔ ∃ p, o = [b] ++ p ∧ Rest .Closed l p := by
  constructor
  · intro r
    cases r <;> first | exact ⟨_, rfl, by assumption⟩ | contradiction
  · rintro ⟨p, rfl, r⟩; exact .quotedEnd h r

private theorem quoted_byte {b : Std.U8} (h : b.val ≠ 96) (l o) :
    Rest .Quoted (b :: l) o ↔ ∃ p, o = [b] ++ p ∧ Rest .Quoted l p := by
  constructor
  · intro r
    cases r <;> first | exact ⟨_, rfl, by assumption⟩ | contradiction
  · rintro ⟨p, rfl, r⟩; exact .quotedByte h r

theorem same_state (a b : State) :
    ⦃⌜True⌝⦄ request.json.MaskState.Insts.CoreCmpPartialEqMaskState.eq a b ⦃⇓ r => ⌜r = true ↔ a = b⌝⦄ := by
  cases a <;> cases b <;> exact total_iff.mpr fun _ => ⟨_, rfl, by constructor <;> intro h <;> first | rfl | cases h | (revert h; decide)⟩

private theorem start_other {b : Std.U8} (h : ¬ Lower b) (h' : ∀ bound, b = (⟨42, bound⟩ : Std.U8) → False)
    (h'' : ∀ bound, b = (⟨96, bound⟩ : Std.U8) → False) (l o) : ¬ Rest .Start (b :: l) o :=
  start_no h (fun e => h' (by decide) (UScalar.val_inj e)) (fun e => h'' (by decide) (UScalar.val_inj e)) l o

macro "by_value" : tactic => `(tactic| first
  | rfl
  | ((try simp only [Lower, Upper, NameByte, Primitives.uscalar_le_iff, Primitives.uscalar_eq_iff, ge_iff_le] at *)
     subst_vars
     omega))

theorem plain_snake {b : Std.U8} (h : ¬ Upper b) : snakeByte b = [b] := by rw [snakeByte, dite_eq_right h]

theorem upper_snake {b i : Std.U8} (h : Upper b) (e : i.val = b.val + 32) :
    snakeByte b = [⟨95, by decide⟩, i] := by
  rw [snakeByte, dite_eq_left h]
  congr 2
  exact UScalar.val_inj e.symm

theorem step_exact (s : State) (b : Std.U8) (out : alloc.vec.Vec Std.U8) :
    ⦃⌜out.val.length < 2 ^ 41⌝⦄ request.json.step_mask s b out
    ⦃⇓ r => ⌜Steps s b out.val r.1 r.2.val ∧ r.2.val.length ≤ out.val.length + 2⌝⦄ := by
  unfold request.json.step_mask Steps
  have u8 := u8_size
  have usize := usize_size
  cases s <;> mvcgen [-JsonTime.mask_eq_spec, same_state]
  all_goals first
    | omega
    | (simp only [*, List.length_append, List.length_singleton]; omega)
    | (refine ⟨⟨_, by simp only [*, List.append_assoc]; rfl, fun l o =>
          (name_byte ?_ l o).trans (by rw [upper_snake (by by_value) (by assumption)]; rfl)⟩, by first | omega | (simp only [*, List.length_append, List.length_cons, List.length_nil]; omega)⟩; by_value)
    | (refine ⟨⟨_, by assumption, fun l o =>
          (name_byte ?_ l o).trans (by rw [plain_snake (by by_value)])⟩, by first | omega | (simp only [*, List.length_append, List.length_cons, List.length_nil]; omega)⟩; by_value)
    | (refine ⟨⟨[_], by assumption, start_name ?_⟩, by first | omega | (simp only [*, List.length_append, List.length_cons, List.length_nil]; omega)⟩; by_value)
    | (refine ⟨⟨[_], by assumption, start_star ?_⟩, by first | omega | (simp only [*, List.length_append, List.length_cons, List.length_nil]; omega)⟩; by_value)
    | (refine ⟨⟨[_], by assumption, start_quote ?_⟩, by first | omega | (simp only [*, List.length_append, List.length_cons, List.length_nil]; omega)⟩; by_value)
    | (refine ⟨⟨[_], by assumption, name_dot ?_⟩, by first | omega | (simp only [*, List.length_append, List.length_cons, List.length_nil]; omega)⟩; by_value)
    | (refine ⟨⟨[_], by assumption, closed_dot ?_⟩, by first | omega | (simp only [*, List.length_append, List.length_cons, List.length_nil]; omega)⟩; by_value)
    | (refine ⟨⟨[_], by assumption, quoted_end ?_⟩, by first | omega | (simp only [*, List.length_append, List.length_cons, List.length_nil]; omega)⟩; by_value)
    | (refine ⟨⟨[_], by assumption, quoted_byte ?_⟩, by first | omega | (simp only [*, List.length_append, List.length_cons, List.length_nil]; omega)⟩; by_value)
    | (refine ⟨⟨by trivial, name_no ?_ ?_⟩, by first | omega | (simp only [*, List.length_append, List.length_cons, List.length_nil]; omega)⟩ <;> by_value)
    | (refine ⟨⟨by trivial, closed_no ?_⟩, by first | omega | (simp only [*, List.length_append, List.length_cons, List.length_nil]; omega)⟩; by_value)
    | (refine ⟨⟨by trivial, start_other ?_ (by assumption) (by assumption)⟩, by omega⟩; by_value)
    | (exact absurd ((by assumption : _ = true ↔ True).mpr trivial) (by assumption))
    | (exact absurd ((by assumption : _ = true ↔ _ = _).mp (by assumption)) (by simp))
    | by_value

/-! ## One path -/

/-- The binary spelling of a path, or `InvalidMask` when it has none. -/
inductive PathText (l : Bytes) : core.result.Result (alloc.vec.Vec Std.U8) wire.DecodeError → Prop
  | path {v} (spells : Path l v.val) : PathText l (.Ok v)
  | invalid (none : ¬ ∃ o, Path l o) : PathText l (.Err .InvalidMask)

abbrev PathCursor := core.slice.iter.Iter Std.U8 × alloc.vec.Vec Std.U8 × State

theorem normalize_exact (seg : Slice Std.U8) :
    ⦃⌜seg.val.length < 2 ^ 40⌝⦄ request.json.normalize_mask_segment seg ⦃⇓ r => ⌜PathText seg.val r⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  have usize := usize_size
  exact loop_total
    (body := fun s : PathCursor => request.json.normalize_mask_segment_loop.body s.1 s.2.1 s.2.2)
    (fun s => s.2.1.val.length + 2 * s.1.remaining.length ≤ 2 * seg.val.length ∧
      ∀ o, Path seg.val o ↔ ∃ p, o = s.2.1.val ++ p ∧ Rest s.2.2 s.1.remaining p)
    (fun s => s.1.remaining.length) _
    (by
      rintro ⟨⟨remaining⟩, out, s⟩ ⟨room, means⟩
      dsimp only at room means ⊢
      unfold request.json.normalize_mask_segment_loop.body
      cases remaining with
      | nil =>
        have none : (∀ p, ¬ Rest s [] p) → PathText seg.val (.Err .InvalidMask) := fun no =>
          .invalid fun ⟨o, h⟩ => by obtain ⟨p, _, r⟩ := (means o).mp h; exact no p r
        have done' : Rest s [] [] → PathText seg.val (.Ok out) := fun r =>
          .path ((means _).mpr ⟨[], (List.append_nil _).symm, r⟩)
        cases s
        · exact total_iff.mpr fun _ => ⟨_, rfl, none (by intro p r; cases r)⟩
        · exact total_iff.mpr fun _ => ⟨_, rfl, done' .nameEnd⟩
        · exact total_iff.mpr fun _ => ⟨_, rfl, none (by intro p r; cases r)⟩
        · exact total_iff.mpr fun _ => ⟨_, rfl, done' .closedEnd⟩
      | cons b rest =>
        rw [List.length_cons] at room
        refine cut (fun r => r = (some b, ⟨rest⟩)) (total_iff.mpr fun _ => ⟨_, rfl, rfl⟩) fun r hr => ?_
        subst hr
        refine cut _ (total_iff.mpr fun _ => total (step_exact s b out) (by omega)) fun r hr => ?_
        obtain ⟨r, next⟩ := r
        obtain ⟨step, grows⟩ := hr
        cases r with
        | Err e =>
          obtain ⟨rfl, no⟩ := step
          refine total_iff.mpr fun _ => ⟨_, rfl, .invalid fun ⟨o, h⟩ => ?_⟩
          obtain ⟨p, _, r⟩ := (means o).mp h
          exact no _ _ r
        | Ok t =>
          obtain ⟨add, same, moves⟩ := step
          refine total_iff.mpr fun _ => ⟨_, rfl, ⟨by dsimp only at *; omega, fun o => (means o).trans ?_⟩, by simp⟩
          dsimp only at same ⊢
          rw [same]
          constructor
          · rintro ⟨p, rfl, r⟩
            obtain ⟨q, rfl, r'⟩ := (moves _ _).mp r
            exact ⟨q, (List.append_assoc ..).symm, r'⟩
          · rintro ⟨q, rfl, r⟩
            exact ⟨add ++ q, List.append_assoc .., (moves _ _).mpr ⟨q, rfl, r⟩⟩)
    (⟨seg.val⟩, alloc.vec.Vec.new _, .Start) ⟨by simp, fun o => by simp [path_iff]⟩
    (by simp only [LoopBound.steps]; omega)

/-! ## The whole mask -/

/-- The text between commas. A comma between backticks belongs to a map key. -/
def pieces : Bool → Bytes → List Bytes
  | _, [] => [[]]
  | quoted, b :: t =>
    if b.val = 44 ∧ quoted = false then [] :: pieces quoted t
    else match pieces (if b.val = 96 then !quoted else quoted) t with
      | [] => [[b]]
      | p :: ps => (b :: p) :: ps

abbrev Paths := List (alloc.vec.Vec Std.U8)

/-- Paths are read in order. The count is checked before the path that would exceed it. -/
inductive MaskStep (piece : Bytes) (read : Paths) : Answer Paths wire.DecodeError → Prop
  | path {v} (room : read.length ≠ 10000) (spells : Path piece v.val) : MaskStep piece read (.Ok (read ++ [v]))
  | invalid (room : read.length ≠ 10000) (none : ¬ ∃ o, Path piece o) : MaskStep piece read (.Err .InvalidMask)
  | tooMany (full : read.length = 10000) : MaskStep piece read (.Err .TooManyItems)

theorem MaskStep.unique (piece read) (a b) (h : MaskStep piece read a) (h' : MaskStep piece read b) : a = b := by
  cases h with
  | path room spells => cases h' with
    | path _ spells' => rw [Slice.val_inj (spells.unique spells')]
    | invalid _ none => exact (none ⟨_, spells⟩).elim
    | tooMany full => exact (room full).elim
  | invalid room none => cases h' with
    | path _ spells => exact (none ⟨_, spells⟩).elim
    | invalid _ _ => rfl
    | tooMany full => exact (room full).elim
  | tooMany full => cases h' with
    | path room _ => exact (room full).elim
    | invalid room _ => exact (room full).elim
    | tooMany _ => rfl

/-- An empty mask has no paths. Any other is read piece by piece. -/
inductive Mask (raw : Bytes) : Answer Paths wire.DecodeError → Prop
  | empty (h : raw = []) : Mask raw (.Ok [])
  | paths {r} (h : raw ≠ []) (walk : Walk MaskStep (pieces false raw) [] r) : Mask raw r

theorem Mask.unique {raw a b} (h : Mask raw a) (h' : Mask raw b) : a = b := by
  cases h with
  | empty e => cases h' with
    | empty _ => rfl
    | paths no _ => exact (no e).elim
  | paths no walk => cases h' with
    | empty e => exact (no e).elim
    | paths _ walk' => exact walk.unique MaskStep.unique walk'

def listed : core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) wire.DecodeError → Answer Paths wire.DecodeError
  | .Ok v => .Ok v.val
  | .Err e => .Err e

/-- Put bytes already read in front of the piece they belong to. -/
def attach (front : Bytes) : List Bytes → List Bytes
  | [] => [front]
  | p :: ps => (front ++ p) :: ps

theorem pieces_some (q l) : pieces q l ≠ [] := by
  cases l with
  | nil => simp [pieces]
  | cons b t =>
    rw [pieces]
    split
    · simp
    · split <;> simp

theorem attach_nil (q l) : attach [] (pieces q l) = pieces q l := by
  have := pieces_some q l
  cases h : pieces q l with
  | nil => exact (this h).elim
  | cons p ps => rfl

theorem attach_comma (front : Bytes) {b : Std.U8} (h : b.val = 44) (t) :
    attach front (pieces false (b :: t)) = front :: pieces false t := by
  rw [pieces, ite_eq_left ⟨h, rfl⟩, attach, List.append_nil]

theorem attach_byte (front : Bytes) {b : Std.U8} {q : Bool} (h : ¬ (b.val = 44 ∧ q = false)) (t) :
    attach front (pieces q (b :: t)) = attach (front ++ [b]) (pieces (if b.val = 96 then !q else q) t) := by
  rw [pieces, ite_eq_right h]
  split
  · rename_i none; exact (pieces_some _ _ none).elim
  · rename_i same; rw [same]; simp [attach]

/-- What the loop still has to read when it stands at `i` in a piece that began at `start`. -/
def pending (raw : Bytes) (start : Nat) (quoted : Bool) (i : Nat) : List Bytes :=
  if i ≤ raw.length then attach ((raw.take i).drop start) (pieces quoted (raw.drop i)) else []

abbrev MaskCursor := alloc.vec.Vec (alloc.vec.Vec Std.U8) × Std.Usize × Bool × Std.Usize

def MaskLive (raw : Bytes) (s : MaskCursor) : Prop :=
  s.1.val.length ≤ s.2.2.2.val ∧ s.2.1.val ≤ s.2.2.2.val ∧ s.2.2.2.val ≤ raw.length + 1 ∧
    ∀ r, Walk MaskStep (pending raw s.2.1.val s.2.2.1 s.2.2.2.val) s.1.val r → Mask raw r

abbrev MaskMoves (raw : Bytes) (s : MaskCursor)
    (flow : ControlFlow MaskCursor (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) wire.DecodeError)) : Prop :=
  match flow with
  | .cont t => MaskLive raw t ∧ raw.length + 1 - t.2.2.2.val < raw.length + 1 - s.2.2.2.val
  | .done r => Mask raw (listed r)

set_option hygiene false in
/-- Read the piece that ends at `i`. `ahead` is what follows it. -/
macro "piece_steps" : tactic => `(tactic| (
  refine cut (fun m : Std.Usize => m.val = 10000) (total_iff.mpr fun _ => ⟨_, rfl, rfl⟩) fun most hm => ?_
  refine arms (fun h => ?_) fun h => ?_
  · have full : paths.val.length = 10000 := by have := congrArg UScalar.val h; simp at this; omega
    exact total_iff.mpr fun _ => ⟨_, rfl, means _ (here ▸ .refused (.tooMany full))⟩
  have room : paths.val.length ≠ 10000 := fun e => h (UScalar.val_inj (by simp; omega))
  refine cut _ (total_iff.mpr fun _ => total (split_at_spec raw i) (by omega)) fun a ha => ?_
  refine cut _ (total_iff.mpr fun _ => total (split_at_spec a.1 start) (by rw [ha.1]; simp; omega)) fun b hb => ?_
  have seg : b.2.val = (raw.val.take i.val).drop start.val := by rw [hb.2, ha.1]
  refine cut _ (total_iff.mpr fun _ => total (normalize_exact b.2) (by rw [seg]; simp; omega)) fun r hr => ?_
  rw [seg] at hr
  cases hr
  case invalid none => exact total_iff.mpr fun _ => ⟨_, rfl, means _ (here ▸ .refused (.invalid room none))⟩
  rename_i v spells
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine cut _ (total_iff.mpr fun _ => total (push_spec paths v) (by omega)) fun more hmore => ?_
  refine cut _ (total_iff.mpr fun _ => total (add_spec i ⟨1, by decide⟩) (by dsimp only; omega)) fun next hn => ?_
  have hn : next.val = i.val + 1 := hn
  refine total_iff.mpr fun _ => ⟨_, rfl, ⟨?_, ?_, ?_, fun r w => ?_⟩, ?_⟩
  · dsimp only; rw [hmore, List.length_append, List.length_singleton]; omega
  · exact Nat.le_refl _
  · dsimp only; omega
  · refine means r (here ▸ .continued (.path room spells) ?_)
    dsimp only at w
    rw [hmore, hn] at w
    exact ahead ▸ w
  · dsimp only; omega))

theorem mask_step (raw : Slice Std.U8) (short : raw.val.length < 2 ^ 40) (s : MaskCursor) (live : MaskLive raw.val s) :
    ⦃⌜True⌝⦄ request.json.parse_field_mask_loop.body raw s.1 s.2.1 s.2.2.1 s.2.2.2
    ⦃⇓ flow => ⌜MaskMoves raw.val s flow⌝⦄ := by
  obtain ⟨paths, start, quoted, i⟩ := s
  obtain ⟨few, before, inside, means⟩ := live
  have len : raw.len.val = raw.val.length := by simp
  have usize := usize_size
  dsimp only at few before inside means ⊢
  unfold request.json.parse_field_mask_loop.body json.max_array_items
  dsimp (config := { zeta := false, zetaHave := false }) only
  refine arms (fun h => ?_) fun h => ?_
  rotate_left
  · have h : ¬ i.val ≤ raw.len.val := h
    refine total_iff.mpr fun _ => ⟨_, rfl, means _ ?_⟩
    rw [pending, ite_eq_right (by omega)]
    exact .finished
  have h : i.val ≤ raw.val.length := len ▸ h
  rw [pending, ite_eq_left h] at means
  extract_lets -underBinder +onlyGivenNames width
  share later every : (fun q : Bool => ∀ b, raw.val[i.val]? = some b → q = if b.val = 96 then !quoted else quoted) =>
    (MaskMoves raw.val (paths, start, quoted, i))
  · refine arms (fun more => ?_) fun last => ?_
    · refine cut _ (total_iff.mpr fun _ => total (slice_index_spec raw i) (len ▸ more)) fun b hb => ?_
      refine arms (fun tick => every _ ?_) fun plain => every _ ?_
      · intro b' hb'
        cases Option.some.inj (hb.symm.trans hb')
        rw [ite_eq_left (congrArg UScalar.val tick)]
      · intro b' hb'
        cases Option.some.inj (hb.symm.trans hb')
        rw [ite_eq_right fun e => plain (UScalar.val_inj e)]
    · have last : ¬ i.val < raw.len.val := last
      exact every _ fun b hb => absurd (List.getElem?_eq_some_iff.mp hb).1 (by omega)
  intro quoted1 toggled
  refine arms (fun last => ?_) fun notLast => ?_
  · have last : i.val = raw.val.length := len ▸ congrArg UScalar.val last
    have here : attach ((raw.val.take i.val).drop start.val) (pieces quoted (raw.val.drop i.val)) =
        (raw.val.take i.val).drop start.val :: [] := by
      have ended : raw.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [ended]
      simp [pieces, attach]
    have ahead : pending raw.val (i.val + 1) quoted1 (i.val + 1) = [] := ite_eq_right (by omega)
    piece_steps
  have more : i.val < raw.val.length := by
    have : i.val ≠ raw.val.length := fun e => notLast (UScalar.val_inj (e.trans len.symm))
    omega
  refine cut _ (total_iff.mpr fun _ => total (slice_index_spec raw i) more) fun b hb => ?_
  have toggled := toggled b hb
  have front : (raw.val.take (i.val + 1)).drop start.val = (raw.val.take i.val).drop start.val ++ [b] := by
    rw [List.take_add_one, hb, Option.toList_some, List.drop_append_of_le_length (by simp; omega)]
  have onward (ordinary : ¬ (b.val = 44 ∧ quoted = false)) :
      ⦃⌜True⌝⦄ (i + (⟨1, by decide⟩ : Std.Usize) >>= fun i5 =>
        Aeneas.Bounded.Result.ok (ControlFlow.cont (paths, start, quoted1, i5)))
      ⦃⇓ flow => ⌜MaskMoves raw.val (paths, start, quoted, i) flow⌝⦄ := by
    refine cut _ (total_iff.mpr fun _ => total (add_spec i ⟨1, by decide⟩) (by dsimp only; omega)) fun next hn => ?_
    have hn : next.val = i.val + 1 := hn
    refine total_iff.mpr fun _ => ⟨_, rfl, ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      fun r w => means r ?_⟩, by dsimp only; omega⟩
    dsimp only at w
    rw [hn, pending, ite_eq_left (by omega), front, toggled] at w
    rw [drop_at hb, attach_byte _ ordinary]
    exact w
  refine arms (fun comma => ?_) fun other => ?_
  · have comma : b.val = 44 := congrArg UScalar.val comma
    have same : quoted1 = quoted := by rw [toggled, ite_eq_right (by omega)]
    refine arms (fun q => ?_) fun q => ?_
    · exact onward fun h => by rw [same, h.2] at q; cases q
    have plain : quoted = false := by rw [same] at q; exact Bool.eq_false_iff.mpr q
    have here : attach ((raw.val.take i.val).drop start.val) (pieces quoted (raw.val.drop i.val)) =
        (raw.val.take i.val).drop start.val :: pieces false (raw.val.drop (i.val + 1)) := by
      rw [plain, drop_at hb, attach_comma _ comma]
    have ahead : pending raw.val (i.val + 1) quoted1 (i.val + 1) = pieces false (raw.val.drop (i.val + 1)) := by
      rw [pending, ite_eq_left (by omega), List.drop_eq_nil_iff.mpr (by simp; omega), attach_nil, same, plain]
    piece_steps
  · exact onward fun h => other (UScalar.val_inj h.1)

theorem mask_exact (raw : Slice Std.U8) :
    ⦃⌜raw.val.length < 2 ^ 40⌝⦄ request.json.parse_field_mask raw ⦃⇓ r => ⌜Mask raw.val (listed r)⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  have len : raw.len.val = raw.val.length := by simp
  have usize := usize_size
  have walk : raw.val ≠ [] → ⦃⌜True⌝⦄ request.json.parse_field_mask_loop raw (alloc.vec.Vec.new _) ⟨0, by decide⟩
      false ⟨0, by decide⟩ ⦃⇓ r => ⌜Mask raw.val (listed r)⌝⦄ := fun some' => loop_total
    (body := fun s : MaskCursor => request.json.parse_field_mask_loop.body raw s.1 s.2.1 s.2.2.1 s.2.2.2)
    (MaskLive raw.val)
    (fun s => raw.val.length + 1 - s.2.2.2.val) (fun r => Mask raw.val (listed r))
    (fun s live => total_iff.mpr fun _ => by
      obtain ⟨flow, run, moved⟩ := total (mask_step raw short s live) trivial
      exact ⟨flow, run, by cases flow <;> exact moved⟩)
    _ ⟨by simp, Nat.le_refl _, Nat.zero_le _, fun r w => .paths some' (by
      simpa [pending, attach_nil] using w)⟩ (by simp only [LoopBound.steps]; grind)
  unfold request.json.parse_field_mask
  refine cut (fun b => b = true ↔ raw.val = []) (by mvcgen; simp) fun b empty => ?_
  refine arms (fun h => total_iff.mpr fun _ => ⟨_, rfl, .empty (empty.mp h)⟩) fun h => walk fun e => h (empty.mpr e)

end AuthzProof.JsonMask
