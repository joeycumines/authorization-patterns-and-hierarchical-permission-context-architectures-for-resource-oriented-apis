module
public import AuthzProof.GatewayNew

/-! A JSON document as a tree. A document is a list of nodes that name each
    other by place. `Holds` says which tree stands at a place, and which
    places it uses. When no place is used twice, a change at one node changes
    only the value that it belongs to. -/
@[expose] public section
open Aeneas.Bounded authz
set_option linter.deprecated.syntax false
set_option autoImplicit false
namespace AuthzProof.Transcoding

/-- A JSON value. Members keep their order and their names as written. -/
inductive Tree where
  | null
  | flag (b : Bool)
  | number (raw : alloc.vec.Vec Std.U8)
  | text (t : Str)
  | list (items : List Tree)
  | record (members : List (Str × Tree))

abbrev Cells := List json.Value
abbrev Named_ := Str × Tree

mutual
/-- `Holds ns i t own`: the tree `t` stands at `i` and uses the places `own`. -/
inductive Holds (ns : Cells) : Nat → Tree → List Nat → Prop
  | null {i} : ns[i]? = some .Null → Holds ns i .null [i]
  | flag {i b} : ns[i]? = some (.Bool b) → Holds ns i (.flag b) [i]
  | number {i raw} : ns[i]? = some (.Number raw) → Holds ns i (.number raw) [i]
  | text {i t} : ns[i]? = some (.String t) → Holds ns i (.text t) [i]
  | list {i v ts own} : ns[i]? = some (.Array v) → Kids ns (v.val.map fun x => (noName, x)) (ts.map fun t => (noName, t)) own → Holds ns i (.list ts) (i :: own)
  | record {i v ms own} : ns[i]? = some (.Object v) → Kids ns v.val ms own → Holds ns i (.record ms) (i :: own)
inductive Kids (ns : Cells) : List (Str × Std.Usize) → List Named_ → List Nat → Prop
  | nil : Kids ns [] [] []
  | cons {k x t a xs ms b} : Holds ns x.val t a → Kids ns xs ms b → Kids ns ((k, x) :: xs) ((k, t) :: ms) (a ++ b)
end

mutual
theorem Holds.frame {ns ns' : Cells} : ∀ {i t own}, Holds ns i t own → (∀ j ∈ own, ns'[j]? = ns[j]?) → Holds ns' i t own
  | _, _, _, .null h, e => .null ((e _ (by simp)).trans h)
  | _, _, _, .flag h, e => .flag ((e _ (by simp)).trans h)
  | _, _, _, .number h, e => .number ((e _ (by simp)).trans h)
  | _, _, _, .text h, e => .text ((e _ (by simp)).trans h)
  | _, _, _, .list h k, e => .list ((e _ (by simp)).trans h) (k.frame fun j m => e j (by simp [m]))
  | _, _, _, .record h k, e => .record ((e _ (by simp)).trans h) (k.frame fun j m => e j (by simp [m]))
theorem Kids.frame {ns ns' : Cells} : ∀ {xs ms own}, Kids ns xs ms own → (∀ j ∈ own, ns'[j]? = ns[j]?) → Kids ns' xs ms own
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons h k, e => .cons (h.frame fun j m => e j (by simp [m])) (k.frame fun j m => e j (by simp [m]))
end

mutual
theorem Holds.inside {ns : Cells} : ∀ {i t own}, Holds ns i t own → ∀ j ∈ own, j < ns.length
  | _, _, _, .null h, _, m => by simp at m; subst m; exact (List.getElem?_eq_some_iff.mp h).1
  | _, _, _, .flag h, _, m => by simp at m; subst m; exact (List.getElem?_eq_some_iff.mp h).1
  | _, _, _, .number h, _, m => by simp at m; subst m; exact (List.getElem?_eq_some_iff.mp h).1
  | _, _, _, .text h, _, m => by simp at m; subst m; exact (List.getElem?_eq_some_iff.mp h).1
  | _, _, _, .list h k, _, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact (List.getElem?_eq_some_iff.mp h).1
    · exact k.inside _ m
  | _, _, _, .record h k, _, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact (List.getElem?_eq_some_iff.mp h).1
    · exact k.inside _ m
theorem Kids.inside {ns : Cells} : ∀ {xs ms own}, Kids ns xs ms own → ∀ j ∈ own, j < ns.length
  | _, _, _, .nil, _, m => by cases m
  | _, _, _, .cons h k, _, m => (List.mem_append.mp m).elim (h.inside _) (k.inside _)
end

theorem Holds.root {ns i t own} (h : Holds ns i t own) : i ∈ own := by cases h <;> simp

theorem Kids.append {ns xs ys ms ls a b} (h : Kids ns xs ms a) (k : Kids ns ys ls b) : Kids ns (xs ++ ys) (ms ++ ls) (a ++ b) := by
  revert k
  suffices ∀ {xs ms a}, Kids ns xs ms a → Kids ns ys ls b → Kids ns (xs ++ ys) (ms ++ ls) (a ++ b) from this h
  clear h
  intro xs
  induction xs with
  | nil => intro ms a h k; cases h; exact k
  | cons x xs ih =>
    intro ms a h k
    cases h with
    | cons h r => rw [List.append_assoc]; exact .cons h (ih r k)

/-- The parts of a list of members around one of them. -/
theorem Kids.split {ns} : ∀ {xs : List (Str × Std.Usize)} {k x ys ms own}, Kids ns (xs ++ (k, x) :: ys) ms own →
    ∃ pre t post a s b, ms = pre ++ (k, t) :: post ∧ own = a ++ (s ++ b) ∧ Kids ns xs pre a ∧ Holds ns x.val t s ∧ Kids ns ys post b ∧ pre.length = xs.length
  | [], _, _, _, _, _, .cons h k => ⟨[], _, _, [], _, _, rfl, rfl, .nil, h, k, rfl⟩
  | _ :: _, _, _, _, _, _, .cons h k => by
    obtain ⟨pre, t, post, a, s, b, rfl, rfl, p, q, r, l⟩ := k.split
    exact ⟨_ :: pre, t, post, _ ++ a, s, b, rfl, by simp, .cons h p, q, r, by simp [l]⟩

theorem Kids.length {ns} : ∀ {xs ms own}, Kids ns xs ms own → xs.length = ms.length ∧ xs.length ≤ own.length
  | _, _, _, .nil => ⟨rfl, Nat.le_refl _⟩
  | _, _, _, .cons h k => by
    have := k.length; have := List.length_pos_of_mem h.root
    simp only [List.length_cons, List.length_append]; omega

theorem Kids.names {ns} : ∀ {xs ms own}, Kids ns xs ms own → xs.map (·.1) = ms.map (·.1)
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ k => by simp [k.names]

mutual
theorem Holds.unique {ns : Cells} : ∀ {i t own s own'}, Holds ns i t own → Holds ns i s own' → t = s ∧ own = own'
  | _, _, _, _, _, .null h, k => by cases k <;> simp_all
  | _, _, _, _, _, .flag h, k => by cases k <;> simp_all
  | _, _, _, _, _, .number h, k => by cases k <;> simp_all
  | _, _, _, _, _, .text h, k => by cases k <;> simp_all
  | _, _, _, _, _, .list h a, k => by
    cases k with
    | list g b =>
      cases Option.some.inj (h.symm.trans g)
      obtain ⟨e, rfl⟩ := a.unique b
      have := congrArg (List.map Prod.snd) e
      simp only [List.map_map, Function.comp_def, List.map_id'] at this
      exact ⟨by rw [this], rfl⟩
    | _ g => simp_all
  | _, _, _, _, _, .record h a, k => by
    cases k with
    | record g b => cases Option.some.inj (h.symm.trans g); obtain ⟨rfl, rfl⟩ := a.unique b; exact ⟨rfl, rfl⟩
    | _ g => simp_all
theorem Kids.unique {ns : Cells} : ∀ {xs ms own ls own'}, Kids ns xs ms own → Kids ns xs ls own' → ms = ls ∧ own = own'
  | _, _, _, _, _, .nil, k => by cases k; exact ⟨rfl, rfl⟩
  | _, _, _, _, _, .cons h a, k => by
    cases k with
    | cons g b => obtain ⟨rfl, rfl⟩ := h.unique g; obtain ⟨rfl, rfl⟩ := a.unique b; exact ⟨rfl, rfl⟩
end

/-! ## A tree with one member open -/

/-- An object without the value of one member. -/
structure Frame where
  before : List Named_
  key : Str
  behind : List Named_

def Frame.members (f : Frame) (t : Tree) : List Named_ := f.before ++ (f.key, t) :: f.behind
/-- Put a value into nested open members, the innermost first. -/
def plug : List Frame → Tree → Tree
  | [], t => t
  | f :: fs, t => plug fs (.record (f.members t))

theorem plug_append (fs gs : List Frame) (t : Tree) : plug (fs ++ gs) t = plug gs (plug fs t) := by
  induction fs generalizing t with
  | nil => rfl
  | cons f fs ih => exact ih _

/-- The members that lead to a place, the outermost first. -/
def place (fs : List Frame) : List Nat := (fs.map fun f => f.before.length).reverse

/-- `p` is the open member below `root`, and `o` are the places around it. -/
inductive Chain (ns : Cells) (root : Nat) : List Frame → Nat → List Nat → Prop
  | top : Chain ns root [] root []
  | down {fs p o v xs x ys f a b} : Chain ns root fs p o → ns[p]? = some (.Object v) → v.val = xs ++ (f.key, x) :: ys →
      Kids ns xs f.before a → Kids ns ys f.behind b → Chain ns root (f :: fs) x.val (p :: (a ++ b) ++ o)

theorem Chain.frame {ns ns' root fs p o} (h : Chain ns root fs p o) (e : ∀ j ∈ o, ns'[j]? = ns[j]?) : Chain ns' root fs p o := by
  induction h with
  | top => exact .top
  | down _ at_ shape a b ih =>
    exact .down (ih fun j m => e j (by simp [m])) ((e _ (by simp)).trans at_) shape (a.frame fun j m => e j (by simp [m])) (b.frame fun j m => e j (by simp [m]))

theorem Chain.close {ns root fs p o} (h : Chain ns root fs p o) {t s} (k : Holds ns p t s) : ∃ own, Holds ns root (plug fs t) own ∧ own.Perm (s ++ o) := by
  induction h generalizing t s with
  | top => exact ⟨s, k, by simp⟩
  | @down fs p o v xs x ys f a b _ at_ shape before behind ih =>
    have : Holds ns p (.record (f.members t)) (p :: (a ++ (s ++ b))) := .record at_ (by rw [shape]; exact before.append (.cons k behind))
    obtain ⟨own, h, perm⟩ := ih this
    refine ⟨own, h, perm.trans ?_⟩
    simp only [List.cons_append]
    refine List.Perm.trans ?_ List.perm_middle.symm
    refine List.Perm.cons _ ?_
    rw [List.append_assoc, List.append_assoc, List.append_assoc]
    exact List.perm_append_comm_assoc a s (b ++ o)

/-- `root` holds `plug fs t`, with `t` at `p`, and no place is used twice. -/
def Open (ns : Cells) (root : Nat) (fs : List Frame) (p : Nat) (t : Tree) : Prop :=
  ∃ s o, Chain ns root fs p o ∧ Holds ns p t s ∧ (s ++ o).Nodup

/-- `root` holds `t`, and no place is used twice. -/
def Whole (ns : Cells) (root : Nat) (t : Tree) : Prop := ∃ own, Holds ns root t own ∧ own.Nodup

theorem Whole.open_ {ns root t} (h : Whole ns root t) : Open ns root [] root t := by
  obtain ⟨own, h, d⟩ := h; exact ⟨own, [], .top, h, by simpa using d⟩
theorem Open.whole {ns root fs p t} (h : Open ns root fs p t) : Whole ns root (plug fs t) := by
  obtain ⟨s, o, c, h, d⟩ := h
  obtain ⟨own, k, perm⟩ := c.close h
  exact ⟨own, k, perm.nodup_iff.mpr d⟩

theorem Open.valid {ns root fs p t} (h : Open ns root fs p t) : p < ns.length := by
  obtain ⟨s, o, _, h, _⟩ := h; exact h.inside _ h.root

/-- Go into one member. -/
theorem Open.enter {ns root fs p v xs k x ys ms} (h : Open ns root fs p (.record ms)) (at_ : ns[p]? = some (.Object v)) (shape : v.val = xs ++ (k, x) :: ys) :
    ∃ pre t post, ms = pre ++ (k, t) :: post ∧ pre.length = xs.length ∧ Open ns root (⟨pre, k, post⟩ :: fs) x.val t := by
  obtain ⟨s, o, c, h, d⟩ := h
  cases h with
  | record at' kids =>
    cases Option.some.inj (at_.symm.trans at')
    rw [shape] at kids
    obtain ⟨pre, t, post, a, s, b, rfl, rfl, x₁, x₂, x₃, l⟩ := kids.split
    refine ⟨pre, t, post, rfl, l, s, _, .down (f := ⟨pre, k, post⟩) c at_ shape x₁ x₃, x₂, ?_⟩
    refine List.Perm.nodup_iff ?_ |>.mpr d
    simp only [List.cons_append]
    refine List.perm_middle.trans (List.Perm.cons _ ?_)
    rw [List.append_assoc, List.append_assoc, List.append_assoc]
    exact List.perm_append_comm_assoc s a (b ++ o)

/-- Change the node at the open place, and add nodes at the end. -/
theorem Open.change {ns ns' : Cells} {root fs p t t'} (h : Open ns root fs p t) (keep : ∀ j, j ≠ p → j < ns.length → ns'[j]? = ns[j]?)
    (new : ∀ s, Holds ns p t s → s.Nodup → ∃ s', Holds ns' p t' s' ∧ s'.Nodup ∧ ∀ j ∈ s', j ∈ s ∨ ns.length ≤ j) : Open ns' root fs p t' := by
  obtain ⟨s, o, c, h, d⟩ := h
  obtain ⟨d₁, d₂, apart⟩ := List.nodup_append.mp d
  obtain ⟨s', k, d₃, less⟩ := new s h d₁
  clear new
  have around : ∀ j ∈ o, j < ns.length := by
    clear d apart k less h d₂ d₁ d₃ keep
    induction c with
    | top => simp
    | down c at_ _ a b ih =>
      intro j m
      simp only [List.cons_append, List.mem_cons, List.mem_append] at m
      rcases m with rfl | (m | m) | m
      · exact (List.getElem?_eq_some_iff.mp at_).1
      · exact a.inside j m
      · exact b.inside j m
      · exact ih j m
  refine ⟨s', o, c.frame fun j m => keep j (fun e => apart p h.root j m e.symm) (around j m), k, List.nodup_append.mpr ⟨d₃, d₂, fun a m b n e => ?_⟩⟩
  subst e
  rcases less a m with m | big
  · exact apart a m a n rfl
  · exact absurd (around a n) (by omega)

/-! ## Places -/

/-- Follow members from `i`, each by its position. -/
def walk (ns : Cells) : Nat → List Nat → Option Nat
  | i, [] => some i
  | i, k :: ks => match ns[i]? with
    | some (.Object v) => match v.val[k]? with
      | some m => walk ns m.2.val ks
      | none => none
    | _ => none

theorem walk_append {ns} : ∀ {a b i}, walk ns i (a ++ b) = (walk ns i a).bind fun j => walk ns j b
  | [], _, _ => rfl
  | k :: ks, b, i => by
    simp only [List.cons_append, walk]
    split
    · split
      · exact walk_append
      · rfl
    · rfl

theorem Chain.walk {ns root fs p o} (h : Chain ns root fs p o) : Transcoding.walk ns root (place fs) = some p := by
  induction h with
  | top => rfl
  | @down fs p o v xs x ys f a b _ at_ shape before _ ih =>
    have : place (f :: fs) = place fs ++ [xs.length] := by simp [place, before.length.1]
    rw [this, walk_append, ih]
    simp [Transcoding.walk, at_, shape]

/-- Objects only gain members, at the end. -/
def Grows (ns ns' : Cells) : Prop := ∀ (i : Nat) (v : alloc.vec.Vec (Str × Std.Usize)), ns[i]? = some (json.Value.Object v) → ∃ v', ns'[i]? = some (json.Value.Object v') ∧ v.val <+: v'.val

theorem Grows.refl (ns) : Grows ns ns := fun _ v h => ⟨v, h, List.prefix_refl _⟩
theorem Grows.trans {a b c} (h : Grows a b) (k : Grows b c) : Grows a c := fun i v e => by
  obtain ⟨v', e', p⟩ := h i v e
  obtain ⟨v'', e'', q⟩ := k i v' e'
  exact ⟨v'', e'', p.trans q⟩

theorem Grows.walk {ns ns'} (g : Grows ns ns') : ∀ {a i p}, Transcoding.walk ns i a = some p → Transcoding.walk ns' i a = some p
  | [], _, _, h => h
  | k :: ks, i, p, h => by
    simp only [Transcoding.walk] at h ⊢
    split at h
    · rename_i v at_
      split at h
      · rename_i m read
        obtain ⟨v', at', pre⟩ := g i v at_
        rw [at']
        obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp read
        have : v'.val[k]? = some m := by
          obtain ⟨rest, eq⟩ := pre
          rw [← eq, List.getElem?_append_left lt, read]
        simp only [this]
        exact g.walk h
      · cases h
    · cases h

theorem Holds.walked {ns} : ∀ {a i t own p}, Holds ns i t own → Transcoding.walk ns i a = some p → p ∈ own
  | [], _, _, _, _, h, w => by cases w; exact h.root
  | k :: ks, i, t, own, p, h, w => by
    simp only [Transcoding.walk] at w
    split at w
    · rename_i v at_
      split at w
      · rename_i m read
        cases h with
        | record at' kids =>
          cases Option.some.inj (at_.symm.trans at')
          obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp read
          rw [← List.take_append_drop k v.val, List.drop_eq_getElem_cons lt, e] at kids
          obtain ⟨_, _, _, a, s, b, _, rfl, _, h, _, _⟩ := kids.split
          have := h.walked w
          simp [this]
        | _ at' => simp [at_] at at'
      · cases w
    · cases w

/-- No two ways lead to one place. -/
theorem Holds.places {ns} : ∀ {a b i t own p}, Holds ns i t own → own.Nodup → Transcoding.walk ns i a = some p → Transcoding.walk ns i b = some p → a = b := by
  have first : ∀ {k ks i t own p}, Holds ns i t own → own.Nodup → Transcoding.walk ns i (k :: ks) = some p → p ≠ i ∧
      ∃ v, ns[i]? = some (.Object v) ∧ ∃ m, v.val[k]? = some m ∧ Transcoding.walk ns m.2.val ks = some p := by
    intro k ks i t own p h d w
    simp only [Transcoding.walk] at w
    split at w
    · rename_i v at_
      split at w
      · rename_i m read
        refine ⟨fun e => ?_, v, at_, m, read, w⟩
        cases h with
        | record at' kids =>
          cases Option.some.inj (at_.symm.trans at')
          obtain ⟨lt, e'⟩ := List.getElem?_eq_some_iff.mp read
          rw [← List.take_append_drop k v.val, List.drop_eq_getElem_cons lt, e'] at kids
          obtain ⟨_, _, _, a, s, b, _, rfl, _, h, _, _⟩ := kids.split
          have := h.walked w
          exact (List.nodup_cons.mp d).1 (by rw [← e]; simp [this])
        | _ at' => simp [at_] at at'
      · cases w
    · cases w
  intro a
  induction a with
  | nil =>
    intro b i t own p h d x y
    cases x
    cases b with
    | nil => rfl
    | cons k ks => exact ((first h d y).1 rfl).elim
  | cons k ks ih =>
    intro b i t own p h d x y
    cases b with
    | nil => cases y; exact ((first h d x).1 rfl).elim
    | cons l ls =>
      obtain ⟨_, v, at_, m, read, w⟩ := first h d x
      obtain ⟨_, v', at', m', read', w'⟩ := first h d y
      cases Option.some.inj (at_.symm.trans at')
      cases h with
      | record at' kids =>
        cases Option.some.inj (at_.symm.trans at')
        have d := (List.nodup_cons.mp d).2
        have cut : ∀ {j} {n : Str × Std.Usize}, v.val[j]? = some n → v.val = v.val.take j ++ (n.1, n.2) :: v.val.drop (j + 1) := by
          intro j n r
          obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp r
          rw [show (n.1, n.2) = v.val[j] from e.symm, ← List.drop_eq_getElem_cons lt, List.take_append_drop]
        -- Two members have no place in common.
        have apart : ∀ {j l : Nat} {n n' : Str × Std.Usize} {a b p}, j < l → v.val[j]? = some n → v.val[l]? = some n' →
            Transcoding.walk ns n.2.val a = some p → Transcoding.walk ns n'.2.val b = some p → False := by
          intro j l n n' a b p lt r r' w w'
          have kids := kids
          rw [cut r'] at kids
          obtain ⟨_, _, _, o₁, s, o₂, _, rfl, left, h', _, _⟩ := kids.split
          have r₂ : (v.val.take l)[j]? = some n := by rw [List.getElem?_take_of_lt lt]; exact r
          obtain ⟨lt', e⟩ := List.getElem?_eq_some_iff.mp r₂
          rw [← List.take_append_drop j (v.val.take l), List.drop_eq_getElem_cons lt', e] at left
          obtain ⟨_, _, _, _, s', _, _, rfl, _, h, _, _⟩ := left.split
          have x := h.walked w
          have y := h'.walked w'
          exact (List.nodup_append.mp d).2.2 p (by simp [x]) p (by simp [y]) rfl
        rcases Nat.lt_trichotomy k l with lt | rfl | lt
        · exact (apart lt read read' w w').elim
        · cases Option.some.inj (read.symm.trans read')
          rw [cut read] at kids
          obtain ⟨_, _, _, _, s, _, _, rfl, _, h, _, _⟩ := kids.split
          rw [ih h (List.nodup_append.mp (List.nodup_append.mp d).2.1).1 w w']
        · exact (apart lt read' read w' w).elim
      | _ at' => simp [at_] at at'

/-! ## What a parsed document holds -/

/-- The places from `lo` up to `hi`. -/
def Within (lo hi : Nat) (own : List Nat) : Prop := own.Nodup ∧ ∀ j ∈ own, lo ≤ j ∧ j < hi

private theorem extend {ns : Cells} {more : Cells} {j : Nat} (h : j < ns.length) : (ns ++ more)[j]? = ns[j]? := List.getElem?_append_left h

/-- What reading one part leaves behind: new nodes, of which the last one
    holds the value. An array or an object that is still open keeps the
    values that it has. -/
def Made (part : JsonRules.Part) (ns after : Cells) : Prop :=
  ∃ more, after = ns ++ more ∧ more ≠ [] ∧ match part with
    | .value => ∃ t own, Holds after (after.length - 1) t own ∧ Within ns.length after.length own
    | .items xs => ∀ (lo : Nat) (ms : List Tree) (a : List Nat), lo ≤ ns.length → Kids ns (xs.val.map fun x => (noName, x)) (ms.map fun t => (noName, t)) a → Within lo ns.length a →
        ∃ t own, Holds after (after.length - 1) t own ∧ Within lo after.length own
    | .members xs => ∀ (lo : Nat) (ms : List Named_) (a : List Nat), lo ≤ ns.length → Kids ns xs.val ms a → Within lo ns.length a →
        ∃ t own, Holds after (after.length - 1) t own ∧ Within lo after.length own

private theorem closing_node {ns : Cells} {v : json.Value} {lo : Nat} {t : Tree} {a : List Nat} (le : lo ≤ ns.length) (w : Within lo ns.length a)
    (h : Holds (ns ++ [v]) ns.length t (ns.length :: a)) : ∃ t own, Holds (ns ++ [v]) ((ns ++ [v]).length - 1) t own ∧ Within lo (ns ++ [v]).length own := by
  refine ⟨t, _, by simpa using h, List.nodup_cons.mpr ⟨fun m => absurd (w.2 _ m).2 (Nat.lt_irrefl _), w.1⟩, fun j m => ?_⟩
  rcases List.mem_cons.mp m with rfl | m
  · simp [le]
  · have := w.2 j m; simp; omega

private theorem grow {ns more : Cells} {xs ms a} (h : Kids ns xs ms a) : Kids (ns ++ more) xs ms a := h.frame fun j m => extend (h.inside j m)

private theorem add {ns₀ ns₁ : Cells} {lo : Nat} {a s : List Nat} {t x k xs ms} (le : lo ≤ ns₀.length) (kids : Kids ns₁ xs ms a) (w : Within lo ns₀.length a) (h : Holds ns₁ (ns₁.length - 1) t s)
    (w' : Within ns₀.length ns₁.length s) (last : x.val + 1 = ns₁.length) : Kids ns₁ (xs ++ [(k, x)]) (ms ++ [(k, t)]) (a ++ (s ++ [])) ∧ Within lo ns₁.length (a ++ (s ++ [])) := by
  have h : Holds ns₁ x.val t s := by rw [← last] at h; simpa using h
  have top := h.inside _ h.root
  refine ⟨kids.append (.cons h .nil), ?_⟩
  rw [List.append_nil]
  refine ⟨List.nodup_append.mpr ⟨w.1, w'.1, fun i m j n e => ?_⟩, fun j m => ?_⟩
  · subst e; have := w.2 i m; have := w'.2 i n; omega
  · rcases List.mem_append.mp m with m | m
    · have := w.2 j m
      have := w'.2 _ h.root
      omega
    · have := w'.2 j m; omega

theorem parse_made {limit part d l ns rest after} (h : JsonRules.Parse limit part d l ns rest after) : Made part ns after := by
  have none_ : ∀ (ns : Cells), Within ns.length ns.length [] := fun _ => ⟨.nil, by simp⟩
  have last_ : ∀ (ns : Cells) (v : json.Value), (ns ++ [v])[ns.length]? = some v := fun ns v => by simp
  induction h with
  | @leaf d l v rest ns leaf =>
    refine ⟨[v], rfl, by simp, ?_⟩
    have : ∃ t, Holds (ns ++ [v]) ns.length t (ns.length :: []) := by
      cases leaf with
      | string => exact ⟨_, .text (last_ _ _)⟩
      | null => exact ⟨_, .null (last_ _ _)⟩
      | yes => exact ⟨_, .flag (last_ _ _)⟩
      | no => exact ⟨_, .flag (last_ _ _)⟩
      | number => exact ⟨_, .number (last_ _ _)⟩
    obtain ⟨t, h⟩ := this
    exact closing_node (Nat.le_refl _) (none_ ns) h
  | @noItems d b l e rest ns => exact ⟨[_], rfl, by simp, closing_node (Nat.le_refl _) (none_ ns) (.list (ts := []) (last_ _ _) .nil)⟩
  | @noMembers d b l e rest ns => exact ⟨[_], rfl, by simp, closing_node (Nat.le_refl _) (none_ ns) (.record (ms := []) (last_ _ _) .nil)⟩
  | lastItem =>
    refine ⟨[_], rfl, by simp, fun lo ms a le k w => closing_node le w (.list (last_ _ _) (grow k))⟩
  | lastMember =>
    refine ⟨[_], rfl, by simp, fun lo ms a le k w => closing_node le w (.record (last_ _ _) (grow k))⟩
  | @items d b l m rest ns₀ ns₁ ns₂ first one _ _ _ _ _ place list _ ih₁ ih₂ =>
    obtain ⟨m₁, rfl, some₁, t, own, h, w⟩ := ih₁
    obtain ⟨m₂, rfl, _, next⟩ := ih₂
    refine ⟨m₁ ++ m₂, by simp, by simp [some₁], ?_⟩
    obtain ⟨k, w⟩ := add (k := noName) (Nat.le_refl _) (Kids.nil (ns := ns₀ ++ m₁)) (none_ ns₀) h w place
    exact next ns₀.length [t] _ (by simp) (by rw [list]; exact k) w
  | @members d b l t k m rest ns₀ ns₁ ns₂ first one _ _ _ _ place list _ ih₁ ih₂ =>
    obtain ⟨m₁, rfl, some₁, t', own, h, w⟩ := ih₁
    obtain ⟨m₂, rfl, _, next⟩ := ih₂
    refine ⟨m₁ ++ m₂, by simp, by simp [some₁], ?_⟩
    obtain ⟨k, w⟩ := add (k := t) (Nat.le_refl _) (Kids.nil (ns := ns₀ ++ m₁)) (none_ ns₀) h w place
    exact next ns₀.length [(t, t')] _ (by simp) (by rw [list]; exact k) w
  | @nextItem d l b m a rest ns₀ ns₁ ns₂ next xs ys _ _ _ _ place list _ ih₁ ih₂ =>
    obtain ⟨m₁, rfl, some₁, t, own, h, w⟩ := ih₁
    obtain ⟨m₂, rfl, _, go⟩ := ih₂
    refine ⟨m₁ ++ m₂, by simp, by simp [some₁], fun lo ms a le k w' => ?_⟩
    obtain ⟨k, w⟩ := add (k := noName) le (grow (more := m₁) k) w' h w place
    exact go lo (ms ++ [t]) _ (by simp; omega) (by rw [list, List.map_append, List.map_append]; exact k) w
  | @nextMember d l b m t k a rest ns₀ ns₁ ns₂ next xs ys _ _ _ _ _ place list _ ih₁ ih₂ =>
    obtain ⟨m₁, rfl, some₁, t', own, h, w⟩ := ih₁
    obtain ⟨m₂, rfl, _, go⟩ := ih₂
    refine ⟨m₁ ++ m₂, by simp, by simp [some₁], fun lo ms a le k w' => ?_⟩
    obtain ⟨k, w⟩ := add (k := t) le (grow (more := m₁) k) w' h w place
    exact go lo (ms ++ [(t, t')]) _ (by simp; omega) (by rw [list]; exact k) w

/-- Every parsed document is one tree. -/
theorem reads_whole {limit bytes doc} (h : JsonRules.Reads limit bytes doc) : ∃ t, Whole doc.nodes.val doc.root.val t := by
  obtain ⟨_, _, rest, p, _, last⟩ := h
  obtain ⟨more, e, _, t, own, h, w⟩ := parse_made p
  have : doc.root.val = doc.nodes.val.length - 1 := by omega
  exact ⟨t, own, this ▸ h, w.1⟩

#print axioms reads_whole
#print axioms Holds.places
#print axioms Open.change
end AuthzProof.Transcoding
