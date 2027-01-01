module
public import AuthzProof.FencingIdentity
public import AuthzProof.Hierarchy
public import AuthzProof.Prefix
public import AuthzProof.Storage

/-! §3.8: what a session adds to the stored policy is part of the storage key of
    a shared proof. The spelling tells any two such sessions apart, because
    every text and every list is written after its length. -/

@[expose] public section
open Aeneas.Bounded authz
set_option linter.deprecated.syntax false

namespace AuthzProof.SessionSpelling
open Gives Freshness FreshnessComplete Hierarchy

/-! ## What is written -/

abbrev Bytes := List Std.U8

def Count (n : Nat) : Bytes := DecimalBytesSpec n ++ [Colon]
def Part (s : Bytes) : Bytes := Count s.length ++ s
/-- One byte of ASCII. -/
abbrev Mark (n : Nat) (h : n < UScalarTy.U8.size := by decide) : Bytes := [⟨n, h⟩]
def Flag (b : Bool) : Bytes := if b then Mark 43 else Mark 45
def Listed {α : Type} (f : α → Bytes) (l : List α) : Bytes := Count l.length ++ l.flatMap f

def ClassText : descriptor.AccessClass → Bytes
  | .Read => Mark 114 | .Create => Mark 99 | .Update => Mark 117 | .Delete => Mark 100 | .Admin => Mark 97 | .Execute => Mark 120

def TypeText : policy.ResourceType → Bytes
  | .Any => Mark 42
  | .Exact name => Part name.bytes.val

def LimitText (l : policy.Limit) : Bytes := TypeText l.resource ++ ClassText l.class

def CeilingText : policy.Ceiling → Bytes
  | .Unrestricted => Flag false
  | .Restricted limits => Flag true ++ Listed LimitText limits.val

def SiteText (s : policy.ScopedCeiling) : Bytes := Part s.scope.path.bytes.val ++ CeilingText s.ceiling

def ActionText : policy.Action → Bytes
  | .Class c => Flag false ++ ClassText c
  | .Operation name => Flag true ++ Part name.bytes.val

def SelectorText (s : policy.Selector) : Bytes := TypeText s.resource ++ ActionText s.action

def SelectionText : policy.Selection → Bytes
  | .Roles roles => Flag false ++ Listed (fun r : Str => Part r.bytes.val) roles.val
  | .Selectors selectors => Flag true ++ Listed SelectorText selectors.val

def PredicateText : Option Str → Bytes
  | none => Flag false
  | some p => Flag true ++ Part p.bytes.val

def EffectText : policy.Effect → Bytes
  | .Permit => Flag false
  | .Forbid => Flag true

def GrantText (g : policy.Grant) : Bytes :=
  Part g.scope.path.bytes.val ++ (SelectionText g.selection ++ (EffectText g.effect ++
    (CeilingText g.ceiling ++ (PredicateText g.predicate ++ (Flag g.may_error ++ Flag g.private)))))

/-! ## It can be read back -/

/-- Whatever follows, the text of a value ends where it ends, and no other value has it. -/
def Read {α : Type} (f : α → Bytes) : Prop := ∀ a b x y, f a ++ x = f b ++ y → a = b ∧ x = y

theorem count_read : Read Count := fun a b x y h => by
  simp only [Count, List.append_assoc, List.singleton_append] at h
  obtain ⟨d, r⟩ : DecimalBytesSpec a = DecimalBytesSpec b ∧ x = y := by
    revert h
    have na := decimal_no_colon a
    have nb := decimal_no_colon b
    generalize DecimalBytesSpec a = p at na ⊢
    generalize DecimalBytesSpec b = q at nb ⊢
    induction p generalizing q with
    | nil =>
      intro h
      cases q with
      | nil => exact ⟨rfl, (List.cons.inj h).2⟩
      | cons c q => exact absurd ((List.cons.inj h).1 ▸ List.mem_cons_self) nb
    | cons c p ih =>
      intro h
      cases q with
      | nil => exact absurd ((List.cons.inj h).1 ▸ List.mem_cons_self) na
      | cons d q =>
        replace h := List.cons.inj h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨rfl, e⟩ := ih (fun m => na (List.mem_cons_of_mem _ m)) q (fun m => nb (List.mem_cons_of_mem _ m)) h
        exact ⟨rfl, e⟩
  refine ⟨?_, r⟩
  have value (n : Nat) : DigitValue (DecimalBytesSpec n) = n := by
    by_cases z : n = 0
    · subst z; rw [decimalBytesSpec_zero]; decide
    · rw [decimalBytesSpec_pos z]; exact (digits_mean n).1
  rw [← value a, d, value]

theorem part_read : Read Part := fun a b x y h => by
  simp only [Part, List.append_assoc] at h
  obtain ⟨len, rest⟩ := count_read _ _ _ _ h
  exact List.append_inj rest len

theorem flag_read : Read Flag := fun a b x y h => by
  cases a <;> cases b
  · exact ⟨rfl, (List.cons.inj h).2⟩
  · exact absurd (List.cons.inj h).1 (by decide)
  · exact absurd (List.cons.inj h).1 (by decide)
  · exact ⟨rfl, (List.cons.inj h).2⟩

theorem flat_read {α : Type} {f : α → Bytes} (h : Read f) :
    ∀ (a b : List α) x y, a.length = b.length → a.flatMap f ++ x = b.flatMap f ++ y → a = b ∧ x = y
  | [], [], _, _, _, e => ⟨rfl, e⟩
  | [], _ :: _, _, _, l, _ => nomatch l
  | _ :: _, [], _, _, l, _ => nomatch l
  | a :: as, b :: bs, x, y, l, e => by
    simp only [List.flatMap_cons, List.append_assoc] at e
    replace e := h _ _ _ _ e
    obtain ⟨rfl, e⟩ := e
    replace e := flat_read h as bs x y (Nat.succ.inj l) e
    obtain ⟨rfl, e⟩ := e
    exact ⟨rfl, e⟩

theorem listed_read {α : Type} {f : α → Bytes} (h : Read f) : Read (Listed f) := fun a b x y e => by
  simp only [Listed, List.append_assoc] at e
  obtain ⟨len, e⟩ := count_read _ _ _ _ e
  exact flat_read h a b x y len e

theorem str {a b : Str} (e : a.bytes.val = b.bytes.val) : a = b := by
  cases a; cases b; exact congrArg _ (Slice.val_inj e)

theorem text_read : Read fun s : Str => Part s.bytes.val := fun a b x y h => by
  obtain ⟨e, r⟩ := part_read _ _ _ _ h
  exact ⟨str e, r⟩

theorem class_read : Read ClassText := fun a b x y h => by
  cases a <;> cases b <;> first
    | exact ⟨rfl, (List.cons.inj h).2⟩
    | exact absurd (List.cons.inj h).1 (by decide)

/-- Neither a digit nor a colon is a star. -/
private theorem decimal_no_star (n : Nat) : (⟨42, by decide⟩ : Std.U8) ∉ DecimalBytesSpec n := fun mem => by
  have h := (decimal_ascii n _ mem).1; change 48 ≤ 42 at h; omega

private theorem part_star (s : Bytes) {x y : Bytes} (h : Part s ++ x = ⟨42, by decide⟩ :: y) : False := by
  simp only [Part, Count, List.append_assoc] at h
  have some := decimal_no_star s.length
  cases d : DecimalBytesSpec s.length with
  | nil => rw [d] at h; exact absurd (List.cons.inj h).1 (by decide)
  | cons c t => rw [d] at h some; exact some ((List.cons.inj h).1 ▸ List.mem_cons_self)

theorem type_read : Read TypeText := fun a b x y h => by
  cases a with
  | Any =>
    cases b with
    | Any => exact ⟨rfl, (List.cons.inj h).2⟩
    | Exact n => exact (part_star _ h.symm).elim
  | Exact m =>
    cases b with
    | Any => exact (part_star _ h).elim
    | Exact n => obtain ⟨rfl, r⟩ := text_read _ _ _ _ h; exact ⟨rfl, r⟩

theorem limit_read : Read LimitText := fun a b x y h => by
  cases a; cases b
  simp only [LimitText, List.append_assoc] at h
  replace h := type_read _ _ _ _ h
  obtain ⟨rfl, h⟩ := h
  replace h := class_read _ _ _ _ h
  obtain ⟨rfl, h⟩ := h
  exact ⟨rfl, h⟩

theorem ceiling_read : Read CeilingText := fun a b x y h => by
  cases a with
  | Unrestricted =>
    cases b with
    | Unrestricted => exact ⟨rfl, (flag_read _ _ _ _ h).2⟩
    | Restricted l => simp only [CeilingText, List.append_assoc] at h; exact nomatch (flag_read _ _ _ _ h).1
  | Restricted k =>
    cases b with
    | Unrestricted => simp only [CeilingText, List.append_assoc] at h; exact nomatch (flag_read _ _ _ _ h).1
    | Restricted l =>
      simp only [CeilingText, List.append_assoc] at h
      obtain ⟨e, r⟩ := listed_read limit_read _ _ _ _ (flag_read _ _ _ _ h).2
      exact ⟨by rw [Slice.val_inj e], r⟩

/-- A name is its path. -/
private theorem name_eq {a b : name.Name} (ca : Canonical a) (cb : Canonical b)
    (e : a.path.bytes.val = b.path.bytes.val) : a = b := by
  refine (nameEqualityTrue ca cb).mp ?_
  have same : a.path = b.path := by
    rcases ea : a.path with ⟨x⟩
    rcases eb : b.path with ⟨y⟩
    simp only [ea, eb] at e
    rw [Slice.val_inj e]
  simp [nameEquality, same]

/-- The same for values that hold canonical names. -/
def ReadOn {α : Type} (p : α → Prop) (f : α → Bytes) : Prop :=
  ∀ a b x y, p a → p b → f a ++ x = f b ++ y → a = b ∧ x = y

theorem Read.on {α : Type} {p : α → Prop} {f : α → Bytes} (h : Read f) : ReadOn p f := fun a b x y _ _ => h a b x y

theorem flat_read_on {α : Type} {p : α → Prop} {f : α → Bytes} (h : ReadOn p f) :
    ∀ (a b : List α) x y, (∀ v ∈ a, p v) → (∀ v ∈ b, p v) → a.length = b.length →
      a.flatMap f ++ x = b.flatMap f ++ y → a = b ∧ x = y
  | [], [], _, _, _, _, _, e => ⟨rfl, e⟩
  | [], _ :: _, _, _, _, _, l, _ => nomatch l
  | _ :: _, [], _, _, _, _, l, _ => nomatch l
  | a :: as, b :: bs, x, y, pa, pb, l, e => by
    simp only [List.flatMap_cons, List.append_assoc] at e
    replace e := h _ _ _ _ (pa _ List.mem_cons_self) (pb _ List.mem_cons_self) e
    obtain ⟨rfl, e⟩ := e
    obtain ⟨same, rest⟩ := flat_read_on h as bs x y (fun v m => pa v (List.mem_cons_of_mem _ m))
      (fun v m => pb v (List.mem_cons_of_mem _ m)) (Nat.succ.inj l) e
    exact ⟨congrArg _ same, rest⟩

theorem listed_read_on {α : Type} {p : α → Prop} {f : α → Bytes} (h : ReadOn p f) :
    ReadOn (fun l : List α => ∀ v ∈ l, p v) (Listed f) := fun a b x y pa pb e => by
  simp only [Listed, List.append_assoc] at e
  obtain ⟨len, e⟩ := count_read _ _ _ _ e
  exact flat_read_on h a b x y pa pb len e

theorem site_read : ReadOn (fun s : policy.ScopedCeiling => Canonical s.scope) SiteText :=
  fun ⟨sa, la⟩ ⟨sb, lb⟩ x y ca cb h => by
    simp only [SiteText, List.append_assoc] at h
    obtain ⟨scope, h1⟩ := part_read _ _ _ _ h
    obtain ⟨limit, rest⟩ := ceiling_read _ _ _ _ h1
    cases name_eq ca cb scope
    cases limit
    exact ⟨rfl, rest⟩

theorem action_read : Read ActionText := fun a b x y h => by
  cases a with
  | Class c =>
    cases b with
    | Class d =>
      simp only [ActionText, List.append_assoc] at h
      obtain ⟨rfl, r⟩ := class_read _ _ _ _ (flag_read _ _ _ _ h).2
      exact ⟨rfl, r⟩
    | Operation n => simp only [ActionText, List.append_assoc] at h; exact nomatch (flag_read _ _ _ _ h).1
  | Operation m =>
    cases b with
    | Class d => simp only [ActionText, List.append_assoc] at h; exact nomatch (flag_read _ _ _ _ h).1
    | Operation n =>
      simp only [ActionText, List.append_assoc] at h
      obtain ⟨rfl, r⟩ := text_read _ _ _ _ (flag_read _ _ _ _ h).2
      exact ⟨rfl, r⟩

theorem selector_read : Read SelectorText := fun a b x y h => by
  cases a; cases b
  simp only [SelectorText, List.append_assoc] at h
  replace h := type_read _ _ _ _ h
  obtain ⟨rfl, h⟩ := h
  replace h := action_read _ _ _ _ h
  obtain ⟨rfl, h⟩ := h
  exact ⟨rfl, h⟩

theorem selection_read : Read SelectionText := fun a b x y h => by
  cases a with
  | Roles k =>
    cases b with
    | Roles l =>
      simp only [SelectionText, List.append_assoc] at h
      obtain ⟨e, r⟩ := listed_read text_read _ _ _ _ (flag_read _ _ _ _ h).2
      exact ⟨by rw [Slice.val_inj e], r⟩
    | Selectors l => simp only [SelectionText, List.append_assoc] at h; exact nomatch (flag_read _ _ _ _ h).1
  | Selectors k =>
    cases b with
    | Roles l => simp only [SelectionText, List.append_assoc] at h; exact nomatch (flag_read _ _ _ _ h).1
    | Selectors l =>
      simp only [SelectionText, List.append_assoc] at h
      obtain ⟨e, r⟩ := listed_read selector_read _ _ _ _ (flag_read _ _ _ _ h).2
      exact ⟨by rw [Slice.val_inj e], r⟩

theorem predicate_read : Read PredicateText := fun a b x y h => by
  cases a with
  | none =>
    cases b with
    | none => exact ⟨rfl, (flag_read _ _ _ _ h).2⟩
    | some q => simp only [PredicateText, List.append_assoc] at h; exact nomatch (flag_read _ _ _ _ h).1
  | some p =>
    cases b with
    | none => simp only [PredicateText, List.append_assoc] at h; exact nomatch (flag_read _ _ _ _ h).1
    | some q =>
      simp only [PredicateText, List.append_assoc] at h
      obtain ⟨rfl, r⟩ := text_read _ _ _ _ (flag_read _ _ _ _ h).2
      exact ⟨rfl, r⟩

theorem effect_read : Read EffectText := fun a b x y h => by
  cases a <;> cases b <;> have h := flag_read _ _ _ _ h <;> simp_all

theorem grant_read : ReadOn (fun g : policy.Grant => Canonical g.scope) GrantText :=
  fun ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ x y ca cb h => by
    simp only [GrantText, List.append_assoc] at h
    obtain ⟨scope, h1⟩ := part_read _ _ _ _ h
    obtain ⟨selection, h2⟩ := selection_read _ _ _ _ h1
    obtain ⟨effect, h3⟩ := effect_read _ _ _ _ h2
    obtain ⟨ceiling, h4⟩ := ceiling_read _ _ _ _ h3
    obtain ⟨predicate, h5⟩ := predicate_read _ _ _ _ h4
    obtain ⟨may, h6⟩ := flag_read _ _ _ _ h5
    obtain ⟨hidden, rest⟩ := flag_read _ _ _ _ h6
    cases name_eq ca cb scope
    cases selection; cases effect; cases ceiling; cases predicate; cases may; cases hidden
    exact ⟨rfl, rest⟩

/-! ## It is what the code writes -/

/-- A call that adds this text to what it is given, if the machine can hold the two. -/
def Writes (run : Str → Result Str) (text : Bytes) : Prop :=
  ∀ out : Str, out.bytes.val.length + text.length < UScalarTy.Usize.size →
    ∃ out', run out = .ok out' ∧ out'.bytes.val = out.bytes.val ++ text

namespace Writes

theorem push (s : Str) : Writes (fun out => alloc.string.String.push_str out s) s.bytes.val := fun out room =>
  Text.append out s room

theorem next {f g : Str → Result Str} {a b : Bytes} (hf : Writes f a) (hg : Writes g b) :
    Writes (fun out => f out >>= g) (a ++ b) := fun out room => by
  rw [List.length_append] at room
  obtain ⟨o, r, e⟩ := hf out (by omega)
  obtain ⟨o', r', e'⟩ := hg o (by rw [e, List.length_append]; omega)
  exact ⟨o', by show f out >>= g = _; rw [r]; exact r', by rw [e', e, List.append_assoc]⟩

theorem none_ : Writes .ok [] := fun out _ => ⟨out, rfl, (List.append_nil _).symm⟩

theorem eq {f g : Str → Result Str} {a b : Bytes} (hf : Writes f a) (run : ∀ out, g out = f out) (text : b = a) : Writes g b := by
  subst text; exact fun out room => by rw [run]; exact hf out room

/-- A loop that writes each item in turn. -/
theorem each {α : Type} {body : core.slice.iter.Iter α × Str → Result (ControlFlow (core.slice.iter.Iter α × Str) Str)}
    {f : α → Bytes} {w : α → Str → Result Str} (item : ∀ x, Writes (w x) (f x))
    (last : ∀ out, body (⟨[]⟩, out) = .ok (.done out))
    (turn : ∀ x xs out, body (⟨x :: xs⟩, out) = w x out >>= fun out' => .ok (.cont (⟨xs⟩, out')))
    (xs : List α) : Writes (fun out => loop body (⟨xs⟩, out)) (xs.flatMap f) := by
  intro out room
  change ∃ out', iterate body (xs.length + 1) (⟨xs⟩, out) = .ok out' ∧ _
  induction xs generalizing out with
  | nil => exact ⟨out, by simp [iterate, last], by simp⟩
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append] at room
    obtain ⟨o, r, e⟩ := item x out (by omega)
    obtain ⟨o', r', e'⟩ := ih o (by rw [e, List.length_append]; omega)
    refine ⟨o', ?_, by rw [e', e, List.flatMap_cons, List.append_assoc]⟩
    rw [List.length_cons, iterate, turn, r]
    exact r'

end Writes

open policy.spelling

theorem count_writes (n : Std.Usize) : Writes (fun out => count out n) (Count n.val) := fun out room => by
  have cast : (UScalar.cast .U64 n).val = n.val := UScalar.cast_val_of_lt _ n.bound
  simp only [Count, List.length_append, List.length_singleton] at room
  obtain ⟨a, _, ra, rfl, la⟩ := push_number out (UScalar.cast .U64 n) (by rw [cast]; omega)
  have la := (la a).mpr rfl
  rw [cast] at la
  obtain ⟨b, rb, lb⟩ := Text.append a (Str.ofBytes [58]) (by rw [la, List.length_append]; show _ + 1 < _; omega)
  refine ⟨b, by simp only [count, lift, ra, rb, bind_ok], ?_⟩
  rw [lb, la, Count, List.append_assoc]; rfl

theorem text_writes (s : Str) : Writes (fun out => text out s) (Part s.bytes.val) :=
  ((count_writes s.bytes.len).next (.push s)).eq (fun _ => rfl) (by rw [Part, Slice.len_val])

theorem flag_writes (b : Bool) : Writes (fun out => flag out b) (Flag b) := by
  cases b
  · exact (Writes.push (Str.ofBytes [45])).eq (fun _ => rfl) rfl
  · exact (Writes.push (Str.ofBytes [43])).eq (fun _ => rfl) rfl

theorem class_writes (c : descriptor.AccessClass) : Writes (fun out => «class» out c) (ClassText c) := by
  cases c <;> exact (Writes.push _).eq (fun _ => rfl) rfl

theorem type_writes : (t : policy.ResourceType) → Writes (fun out => resource out t) (TypeText t)
  | .Any => (Writes.push (Str.ofBytes [42])).eq (fun _ => rfl) rfl
  | .Exact n => (text_writes n).eq (fun _ => rfl) rfl

theorem limit_writes (l : policy.Limit) : Writes (fun out => resource out l.resource >>= fun o => «class» o l.class) (LimitText l) :=
  (type_writes _).next (class_writes _)

theorem ceiling_writes : (c : policy.Ceiling) → Writes (fun out => ceiling out c) (CeilingText c)
  | .Unrestricted => (flag_writes false).eq (fun _ => rfl) rfl
  | .Restricted limits =>
    ((flag_writes true).next ((count_writes limits.len).next (Writes.each (body := fun (i, o) => ceiling_loop.body i o) limit_writes (fun _ => rfl)
      (fun l _ out => by simp only [ceiling_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok]; cases resource out l.resource <;> rfl) limits.val))).eq
      (fun _ => rfl) (by rw [CeilingText, Listed, alloc.vec.Vec.len_val])

theorem site_writes (s : policy.ScopedCeiling) :
    Writes (fun out => text out s.scope.path >>= fun o => ceiling o s.ceiling) (SiteText s) :=
  (text_writes _).next (ceiling_writes _)

theorem sites_writes (l : Slice policy.ScopedCeiling) : Writes (fun out => sites out l) (Listed SiteText l.val) :=
  ((count_writes l.len).next (Writes.each (body := fun (i, o) => sites_loop.body i o) site_writes (fun _ => rfl)
      (fun s _ out => by
        simp only [sites_loop.body, core.slice.iter.IteratorSliceIter.next_cons, name.Name.as_str, bind_ok]
        cases h : text out s.scope.path <;> simp only [alloc.string.String.deref, alloc.string.String.as_str, bind_ok, h] <;> rfl) l.val)).eq
    (fun _ => rfl) (by rw [Listed, Slice.len_val])

theorem selector_writes : (s : policy.Selector) → Writes (fun out => selector out s) (SelectorText s)
  | ⟨r, .Class c⟩ => ((type_writes r).next ((flag_writes false).next (class_writes c))).eq (fun _ => rfl) rfl
  | ⟨r, .Operation n⟩ => ((type_writes r).next ((flag_writes true).next (text_writes n))).eq (fun _ => rfl) rfl

theorem selection_writes : (s : policy.Selection) → Writes (fun out => selection out s) (SelectionText s)
  | .Roles l => ((flag_writes false).next ((count_writes l.len).next
      (Writes.each (body := fun (i, o) => selection_loop0.body i o) (w := fun r out => text out r) text_writes (fun _ => rfl) (fun _ _ _ => rfl) l.val))).eq (fun _ => rfl)
      (by rw [SelectionText, Listed, alloc.vec.Vec.len_val])
  | .Selectors l => ((flag_writes true).next ((count_writes l.len).next
      (Writes.each (body := fun (i, o) => selection_loop1.body i o) (w := fun r out => selector out r) selector_writes (fun _ => rfl) (fun _ _ _ => rfl) l.val))).eq (fun _ => rfl)
      (by rw [SelectionText, Listed, alloc.vec.Vec.len_val])

theorem grant_writes : (g : policy.Grant) → Writes (fun out => grant out g) (GrantText g)
  | ⟨scope, listed, effect, limit, predicate, may, own⟩ => by
    have effects : Writes (fun out => flag out (match effect with | .Permit => false | .Forbid => true)) (EffectText effect) := by
      cases effect <;> exact flag_writes _
    have named : Writes (fun out => match predicate with | none => .ok out | some p => text out p)
        (match predicate with | none => [] | some p => Part p.bytes.val) := by
      cases predicate with
      | none => exact .none_
      | some p => exact text_writes p
    refine ((text_writes scope.path).next ((selection_writes listed).next (effects.next ((ceiling_writes limit).next
      ((flag_writes predicate.isSome).next (named.next ((flag_writes may).next (flag_writes own)))))))).eq (fun out => ?_) ?_
    · cases effect <;> cases predicate <;> rfl
    · cases predicate <;> simp [GrantText, PredicateText]

theorem grants_writes (l : Slice policy.Grant) : Writes (fun out => grants out l) (Listed GrantText l.val) :=
  ((count_writes l.len).next (Writes.each (body := fun (i, o) => grants_loop.body i o) (w := fun g out => grant out g) grant_writes (fun _ => rfl) (fun _ _ _ => rfl) l.val)).eq
    (fun _ => rfl) (by rw [Listed, Slice.len_val])

/-! ## A session's own grants and ceilings -/

/-- Grants that replace the stored assignments are told apart from grants that add to them. -/
def GrantsText : server.ResolvedGrants → Bytes
  | .Replace l => Mark 61 ++ Listed GrantText l.val
  | .Supplement l => Mark 43 ++ Listed GrantText l.val

def SessionText (c : server.Caller) : Bytes :=
  CeilingText c.credential ++ (Listed SiteText c.sites.val ++ GrantsText c.grants)

/-- Heap bytes. Every count here is of an allocation that is live while the caller is. -/
def TypeBytes : policy.ResourceType → Nat
  | .Any => 0
  | .Exact n => n.bytes.val.length

def CeilingBytes : policy.Ceiling → Nat
  | .Unrestricted => 0
  | .Restricted l => (l.val.map fun x => 32 + TypeBytes x.resource).sum

def SiteBytes (s : policy.ScopedCeiling) : Nat := 72 + (s.scope.path.bytes.val.length + CeilingBytes s.ceiling)

def SelectorBytes (s : policy.Selector) : Nat :=
  48 + (TypeBytes s.resource + match s.action with | .Class _ => 0 | .Operation n => n.bytes.val.length)

def SelectionBytes : policy.Selection → Nat
  | .Roles l => (l.val.map fun r => 24 + r.bytes.val.length).sum
  | .Selectors l => (l.val.map SelectorBytes).sum

def GrantBytes (g : policy.Grant) : Nat :=
  136 + (g.scope.path.bytes.val.length + (SelectionBytes g.selection + (CeilingBytes g.ceiling +
    match g.predicate with | none => 0 | some p => p.bytes.val.length)))

def GrantsBytes : server.ResolvedGrants → Nat
  | .Replace l | .Supplement l => (l.val.map GrantBytes).sum

def SessionBytes (c : server.Caller) : Nat :=
  CeilingBytes c.credential + ((c.sites.val.map SiteBytes).sum + GrantsBytes c.grants)

theorem count_length {n : Nat} (h : n < UScalarTy.Usize.size) : (Count n).length ≤ 21 := by
  have := decimalBytesSpec_length ⟨n, h⟩
  rw [Count, List.length_append, List.length_singleton]
  exact Nat.succ_le_succ this

theorem part_length (s : Str) : (Part s.bytes.val).length ≤ 21 + s.bytes.val.length := by
  rw [Part, List.length_append]
  exact Nat.add_le_add_right (count_length s.bytes.bound) _

theorem listed_length {α : Type} {f : α → Bytes} {n : α → Nat} (each : ∀ x, (f x).length ≤ n x) (l : Slice α) :
    (Listed f l.val).length ≤ 21 + (l.val.map n).sum := by
  rw [Listed, List.length_append]
  refine Nat.add_le_add (count_length l.bound) ?_
  induction l.val with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (each x) ih

theorem flag_length (b : Bool) : (Flag b).length = 1 := by cases b <;> rfl
theorem class_length (c : descriptor.AccessClass) : (ClassText c).length = 1 := by cases c <;> rfl

theorem type_length : (t : policy.ResourceType) → (TypeText t).length ≤ 21 + TypeBytes t
  | .Any => by simp [TypeText, TypeBytes]
  | .Exact n => part_length n

theorem limit_length (l : policy.Limit) : (LimitText l).length ≤ 32 + TypeBytes l.resource := by
  have := type_length l.resource
  rw [LimitText, List.length_append, class_length]; omega

theorem ceiling_length : (c : policy.Ceiling) → (CeilingText c).length ≤ 22 + CeilingBytes c
  | .Unrestricted => by simp [CeilingText, flag_length, CeilingBytes]
  | .Restricted l => by
    have := listed_length limit_length l
    rw [CeilingText, List.length_append, flag_length, CeilingBytes]; omega

theorem site_length (s : policy.ScopedCeiling) : (SiteText s).length ≤ SiteBytes s := by
  have a := part_length s.scope.path
  have b := ceiling_length s.ceiling
  rw [SiteText, List.length_append, SiteBytes]; omega

theorem selector_length (s : policy.Selector) : (SelectorText s).length ≤ SelectorBytes s := by
  obtain ⟨r, action⟩ := s
  have a := type_length r
  cases action with
  | Class c => simp only [SelectorText, ActionText, SelectorBytes, List.length_append, flag_length, class_length] at *; omega
  | Operation n =>
    have b := part_length n
    simp only [SelectorText, ActionText, SelectorBytes, List.length_append, flag_length] at *; omega

theorem selection_length : (s : policy.Selection) → (SelectionText s).length ≤ 22 + SelectionBytes s
  | .Roles l => by
    have := listed_length (f := fun r : Str => Part r.bytes.val) (n := fun r => 24 + r.bytes.val.length)
      (fun r => Nat.le_trans (part_length r) (by omega)) l
    rw [SelectionText, List.length_append, flag_length]
    exact Nat.le_trans (Nat.add_le_add_left this 1) (Nat.le_of_eq (Nat.add_assoc 1 21 _).symm)
  | .Selectors l => by
    have := listed_length selector_length l
    rw [SelectionText, List.length_append, flag_length]
    exact Nat.le_trans (Nat.add_le_add_left this 1) (Nat.le_of_eq (Nat.add_assoc 1 21 _).symm)

theorem grant_length (g : policy.Grant) : (GrantText g).length ≤ GrantBytes g := by
  have a := part_length g.scope.path
  have b := selection_length g.selection
  have c := ceiling_length g.ceiling
  have e : (EffectText g.effect).length = 1 := by cases g.effect <;> rfl
  have p : (PredicateText g.predicate).length ≤ 22 + (match g.predicate with | none => 0 | some p => p.bytes.val.length) := by
    cases g.predicate with
    | none => simp [PredicateText, flag_length]
    | some p =>
      have := part_length p
      simp only [PredicateText, List.length_append, flag_length]; omega
  simp only [GrantText, List.length_append, flag_length, GrantBytes, e]; omega

/-- The spelling is never much longer than the caller itself. -/
theorem session_length (c : server.Caller) : (SessionText c).length ≤ 65 + SessionBytes c := by
  have a := ceiling_length c.credential
  have b := listed_length site_length c.sites
  have g : (GrantsText c.grants).length ≤ 22 + GrantsBytes c.grants := by
    cases c.grants with
    | Replace l => have := listed_length grant_length l; simp only [GrantsText, GrantsBytes, List.length_append, List.length_singleton]; omega
    | Supplement l => have := listed_length grant_length l; simp only [GrantsText, GrantsBytes, List.length_append, List.length_singleton]; omega
  simp only [SessionText, SessionBytes, List.length_append]; omega

/-- **The code writes this text** for every caller that fits in memory. -/
theorem session_exact (c : server.Caller) (live : Storage.Addressable 1 (SessionBytes c)) :
    ∃ s, server.cache.session c = .ok s ∧ s.bytes.val = SessionText c := by
  have room : (SessionText c).length < UScalarTy.Usize.size := by
    have a := session_length c
    have b := live.count
    have cap : 65 + Storage.userEnd < UScalarTy.Usize.size := by decide
    omega
  have rest : Writes (fun out => match c.grants with
      | .Replace l => alloc.string.String.push_str out (Str.ofBytes [61]) >>= fun o => grants o (alloc.vec.Vec.deref l)
      | .Supplement l => alloc.string.String.push_str out (Str.ofBytes [43]) >>= fun o => grants o (alloc.vec.Vec.deref l)) (GrantsText c.grants) := by
    cases c.grants with
    | Replace l => exact ((Writes.push (Str.ofBytes [61])).next (grants_writes l)).eq (fun _ => rfl) rfl
    | Supplement l => exact ((Writes.push (Str.ofBytes [43])).next (grants_writes l)).eq (fun _ => rfl) rfl
  have blank : (Str.ofBytes []).bytes.val = [] := rfl
  obtain ⟨s, run, text⟩ := ((ceiling_writes c.credential).next ((sites_writes c.sites).next rest)) (Str.ofBytes [])
    (by rw [blank, List.length_nil, Nat.zero_add]; exact room)
  exact ⟨s, run, by rw [text, blank]; rfl⟩

/-- **Two sessions with one spelling are one session**, as far as the rules they resolve to are concerned. -/
theorem session_tells {a b : server.Caller} (same : SessionText a = SessionText b)
    (sa : ∀ s ∈ a.sites.val, Canonical s.scope) (sb : ∀ s ∈ b.sites.val, Canonical s.scope)
    (ga : ∀ g ∈ (Storage.supplied a).val, Canonical g.scope) (gb : ∀ g ∈ (Storage.supplied b).val, Canonical g.scope) :
    a.credential = b.credential ∧ a.sites = b.sites ∧ a.grants = b.grants := by
  unfold SessionText at same
  obtain ⟨cred, same⟩ := ceiling_read _ _ _ _ same
  obtain ⟨sites, same⟩ := listed_read_on site_read _ _ _ _ sa sb same
  refine ⟨cred, Slice.val_inj sites, ?_⟩
  have grants {l m : alloc.vec.Vec policy.Grant} (h : Listed GrantText l.val = Listed GrantText m.val)
      (hl : ∀ g ∈ l.val, Canonical g.scope) (hm : ∀ g ∈ m.val, Canonical g.scope) : l = m :=
    Slice.val_inj (listed_read_on grant_read _ _ [] [] hl hm (by simpa using h)).1
  unfold Storage.supplied at ga gb
  cases ea : a.grants <;> cases eb : b.grants <;> rw [ea] at ga same <;> rw [eb] at gb same <;> simp only [GrantsText] at same
  · rw [grants (List.append_cancel_left same) ga gb]
  · exact absurd (List.cons.inj same).1 (by decide)
  · exact absurd (List.cons.inj same).1 (by decide)
  · rw [grants (List.append_cancel_left same) ga gb]

#print axioms session_exact
#print axioms session_tells
end AuthzProof.SessionSpelling
