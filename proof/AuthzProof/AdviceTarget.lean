module
public import AuthzProof.AdviceHistory
public import AuthzProof.Alternation
public import AuthzProof.PlanNames

/-! §4.4, "Evaluating a target". The verdict on one concrete or wildcard
    target, exactly, from the winning snapshot alone. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.Advice
open Triple Grants Hierarchy ClientExpand Gives
open PlanNames (leading)

/-! ## The names a key can be used at -/

/-- The patterns the client's descriptors give a key; none for a key they lack. -/
def Patterns (cat : descriptor.Catalog) (key : Str) (ps : List domain.Pattern) : Prop :=
  (∃ e, Entry cat key e ∧ ps = e.patterns.val) ∨ (¬ Known cat key ∧ ps = [])

theorem Patterns.unique {cat key ps qs} (a : Patterns cat key ps) (b : Patterns cat key qs) : ps = qs := by
  rcases a with ⟨e, h, rfl⟩ | ⟨none, rfl⟩ <;> rcases b with ⟨e', h', rfl⟩ | ⟨none', rfl⟩
  · rw [Scan.First.unique h h']
  · exact (none' (known_entry h)).elim
  · exact (none (known_entry h')).elim
  · rfl

theorem target_patterns (cat : descriptor.Catalog) (key : Str) :
    ∃ ps, client.target_patterns cat key = .ok ps ∧ Patterns cat key ps.val := by
  obtain ⟨r, run, law⟩ := Lookup.key cat key
  unfold client.target_patterns
  simp only [alloc.string.String.deref, alloc.string.String.as_str, bind_ok, run]
  cases r with
  | none => exact ⟨_, rfl, .inr ⟨fun ⟨k, m, e⟩ => law k m e, by simp [Array.to_slice, Std.Array.empty]⟩⟩
  | some e => exact ⟨_, rfl, .inl ⟨e, law, rfl⟩⟩

/-! ## A concrete name -/

/-- One of these claims is of the kind and covers the name. -/
def Has (A : client.Claim → Prop) (kind : context.Kind) (n : name.Name) : Prop :=
  ∃ k, A k ∧ k.kind = kind ∧ Region.InRegion k.region n

theorem kind_is (a b : context.Kind) : Tests (context.Kind.Insts.CoreCmpPartialEqKind.eq a b) (a = b) := by
  cases a <;> cases b <;> first | exact ⟨true, rfl, yes rfl⟩ | exact ⟨false, rfl, no nofun⟩

/-- A scan for a claim of one kind that passes a further test. -/
theorem kind_scan (xs : Slice client.Claim) (kind : context.Kind) (body : Std.Usize → Result (ControlFlow Std.Usize Bool))
    (test : client.Claim → Result Bool) (P : client.Claim → Prop) (tested : ∀ k ∈ xs.val, Tests (test k) (P k))
    (stop : ∀ i : Std.Usize, ¬ i < Slice.len xs → body i = .ok (.done false))
    (turn : ∀ (i : Std.Usize) (k : client.Claim), i < Slice.len xs → Slice.index_usize xs i = .ok k →
      body i = context.Kind.Insts.CoreCmpPartialEqKind.eq k.kind kind >>= fun b => if b then
        test k >>= fun b => if b then .ok (.done true) else (i + (⟨1, by decide⟩ : Std.Usize)) >>= fun j => .ok (.cont j)
        else (i + (⟨1, by decide⟩ : Std.Usize)) >>= fun j => .ok (.cont j)) :
    Tests (loop body (⟨0, by decide⟩ : Std.Usize)) (∃ k ∈ xs.val, k.kind = kind ∧ P k) := by
  refine index_any xs body (fun k => k.kind = kind ∧ P k) stop fun i k h m at_ => ?_
  obtain ⟨b, r, l⟩ := kind_is k.kind kind
  obtain ⟨d, r', l'⟩ := tested k m
  rw [turn i k h at_, r, bind_ok]
  cases b with
  | false => exact ⟨false, no fun x => Bool.noConfusion (l.mpr x.1), rfl⟩
  | true =>
    rw [ite_eq_left rfl, r', bind_ok]
    exact ⟨d, l'.trans ⟨fun x => ⟨l.mp rfl, x⟩, And.right⟩, rfl⟩

theorem target_has_kind (n : name.Name) (all : Slice client.Claim) (kind : context.Kind) {A : client.Claim → Prop}
    (are : ∀ k, k ∈ all.val ↔ A k) : Tests (client.target_has_kind n all kind) (Has A kind n) := by
  refine (kind_scan all kind _ (fun k => domain.Region.covers k.region n) (fun k => Region.InRegion k.region n)
    (fun k _ => Region.covers_total k.region n)
    (fun i h => by simp only [client.target_has_kind_loop.body, h, ↓reduceIte])
    fun i k h at_ => by simp only [client.target_has_kind_loop.body, h, ↓reduceIte, at_, bind_ok]).same ?_
  exact exists_congr fun k => and_congr_left fun _ => are k

/-- What the winning snapshot proves at a name. `A` are all of its claims there; only the live ones `L` prove anything. -/
def PointVerdict (A L : client.Claim → Prop) (n : name.Name) : client.Verdict → Prop :=
  Pick (Has A .Allow n ∧ Has A .Deny n) (· = .Unloaded) <| Pick (Has L .Allow n) (· = .Allow) <|
    Pick (Has L .Deny n) (· = .DenyPolicy) <| Pick (Has L .Conditional n) (· = .Conditional) (· = .Unloaded)

abbrev Finding := client.Verdict × Option Std.Usize

/-- §4.4 for a concrete name: outside the key's names, or where no snapshot speaks, nothing is loaded. -/
def PointFinding (cat : descriptor.Catalog) (h : List client.Frame) (key : Str) (n : name.Name) (now : freshness.Timestamp)
    (maximum : context.Profile) (out : Finding) : Prop :=
  ∃ ps w, Patterns cat key ps ∧ Winner h (.Target (.Concrete n)) w ∧
    Pick (∃ p ∈ ps, Binds p n)
      (match w with
        | none => fun out : Finding => out = (.Unloaded, none)
        | some t => fun out : Finding => out.2 = some t ∧
            PointVerdict (Says (fun _ => True) h t (.Target (.Concrete n)) key) (Says (Live now maximum) h t (.Target (.Concrete n)) key) n out.1)
      (· = (.Unloaded, none)) out

theorem evaluate_point (s : client.Advice) (clean : Clean s.history.val) (key : Str) (n : name.Name)
    (now : freshness.Timestamp) (maximum : context.Profile) :
    ∃ out, client.Advice.evaluate_target s key (.Concrete n) now maximum = .ok out ∧
      PointFinding s.catalog s.history.val key n now maximum out := by
  obtain ⟨ps, look, pats⟩ := target_patterns s.catalog key
  obtain ⟨b, inside, bind_⟩ := in_domain ps n
  obtain ⟨w, win, won⟩ := winning_slot s (.Target (.Concrete n)) clean.replies
  have clone : client.QueryTarget.Insts.CoreCloneClone.clone (.Concrete n) = .ok (.Concrete n) := by
    simp only [client.QueryTarget.Insts.CoreCloneClone.clone, nameClone, bind_ok]
  unfold client.Advice.evaluate_target
  simp only [look, bind_ok, inside]
  cases b with
  | false =>
    exact ⟨_, rfl, ps.val, w, pats, won, .inr ⟨fun h => Bool.noConfusion (bind_.mpr h), rfl⟩⟩
  | true =>
  simp only [↓reduceIte, clone, bind_ok, win]
  cases w with
  | none => exact ⟨_, rfl, ps.val, none, pats, won, .inl ⟨bind_.mp rfl, rfl⟩⟩
  | some t =>
  obtain ⟨latest, newest, size, found⟩ := latest_contexts s.history t (.Target (.Concrete n)) clean.replies
    (by have := clean.many; omega)
  obtain ⟨all, gather, are⟩ := claims_for_latest clean key size found
  obtain ⟨live, alive, lives⟩ := live_claims s clean key now maximum size found
  obtain ⟨b1, r1, l1⟩ := target_has_kind n all .Allow are
  obtain ⟨b2, r2, l2⟩ := target_has_kind n all .Deny are
  obtain ⟨b3, r3, l3⟩ := target_has_kind n live .Allow lives
  obtain ⟨b4, r4, l4⟩ := target_has_kind n live .Deny lives
  obtain ⟨b5, r5, l5⟩ := target_has_kind n live .Conditional lives
  simp only [newest, bind_ok, Vec.deref_eq, gather, client.target_conflict, r1]
  have law : ∃ v, (if b1 = true ∧ b2 = true then client.Verdict.Unloaded else if b3 = true then .Allow
      else if b4 = true then .DenyPolicy else if b5 = true then .Conditional else .Unloaded) = v ∧
      PointVerdict (Says (fun _ => True) s.history.val t (.Target (.Concrete n)) key)
        (Says (Live now maximum) s.history.val t (.Target (.Concrete n)) key) n v := by
    refine ⟨_, rfl, ?_⟩
    unfold PointVerdict Pick
    rw [← l1, ← l2, ← l3, ← l4, ← l5]
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> simp
  obtain ⟨v, eq, law⟩ := law
  refine ⟨(v, some t), ?_, ps.val, some t, pats, won, .inl ⟨bind_.mp rfl, rfl, law⟩⟩
  subst eq
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    simp [r2, alive, client.target_verdict, r3, r4, r5]

/-! ## The names a wildcard stands for -/

/-- One segment of a domain pattern as the request narrows it. An ID is never one of a pattern's literals. -/
inductive Narrowed : domain.Atom → domain.Atom → domain.Atom → Prop
  | same (w : Str) : Narrowed (.Literal w) (.Literal w) (.Literal w)
  | chosen (v w : Str) : Narrowed (.Id v) (.Literal w) (.Literal w)
  | open_ (v u : Str) : Narrowed (.Id v) (.Id u) (.Id v)

def Narrows (d q r : domain.Pattern) : Prop :=
  d.atoms.val.length = q.atoms.val.length ∧ r.atoms.val.length = d.atoms.val.length ∧
    ∀ (i : Nat) (a b : domain.Atom), d.atoms.val[i]? = some a → q.atoms.val[i]? = some b → ∃ c, r.atoms.val[i]? = some c ∧ Narrowed a b c

theorem Narrowed.unique {a b c c'} (h : Narrowed a b c) (g : Narrowed a b c') : c = c' := by
  cases h <;> cases g <;> rfl

theorem Narrows.unique {d q r r' : domain.Pattern} (h : Narrows d q r) (g : Narrows d q r') : r = r' := by
  have same : r.atoms.val = r'.atoms.val := by
    refine List.ext_getElem? fun i => ?_
    by_cases lt : i < d.atoms.val.length
    · obtain ⟨c, e, n⟩ := h.2.2 i _ _ (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem (h.1 ▸ lt))
      obtain ⟨c', e', n'⟩ := g.2.2 i _ _ (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem (h.1 ▸ lt))
      rw [e, e', n.unique n']
    · rw [List.getElem?_eq_none (by have := h.2.1; omega), List.getElem?_eq_none (by have := g.2.1; omega)]
  cases r; cases r'
  exact congrArg domain.Pattern.mk (Slice.val_inj same)

/-- The literal and variable cases of one segment, decided. -/
theorem narrow_atom (a b : domain.Atom) : (∃ c, Narrowed a b c) ∨ ∀ c, ¬ Narrowed a b c := by
  cases a with
  | Id v => cases b with
    | Literal w => exact .inl ⟨_, .chosen v w⟩
    | Id u => exact .inl ⟨_, .open_ v u⟩
  | Literal v => cases b with
    | Id u => exact .inr nofun
    | Literal w =>
      by_cases e : v = w
      · subst e; exact .inl ⟨_, .same v⟩
      · exact .inr fun c h => by cases h; exact e rfl

theorem restrict_pair (d q : domain.Pattern) :
    ∃ r, client.restrict_pattern_pair d q = .ok r ∧ ∀ p, r = some p ↔ Narrows d q p := by
  unfold client.restrict_pattern_pair
  by_cases len : d.atoms.val.length = q.atoms.val.length
  case neg =>
    have ne : (Vec.len d.atoms != Vec.len q.atoms) = true := bne_iff_ne.mpr fun e => len (by
      rw [← alloc.vec.Vec.len_val, ← alloc.vec.Vec.len_val, e])
    simp only [ne, ↓reduceIte]
    exact ⟨none, rfl, fun p => ⟨nofun, fun h => (len h.1).elim⟩⟩
  have eq : (Vec.len d.atoms != Vec.len q.atoms) = false := by
    have : Vec.len d.atoms = Vec.len q.atoms := UScalar.val_inj (by rw [alloc.vec.Vec.len_val, alloc.vec.Vec.len_val, len])
    simp [this]
  simp only [eq, Bool.false_eq_true, ↓reduceIte]
  have fits := d.atoms.bound
  suffices h : ∃ r, client.restrict_pattern_pair_loop d.atoms q.atoms (Vec.new domain.Atom) (⟨0, by decide⟩ : Std.Usize) = .ok r ∧
      match r with
      | some p => Narrows d q p
      | none => ∀ p, ¬ Narrows d q p by
    obtain ⟨r, run, law⟩ := h
    refine ⟨r, run, fun p => ?_⟩
    cases r with
    | none => exact ⟨nofun, fun h => (law p h).elim⟩
    | some o => exact ⟨fun e => Option.some.inj e ▸ law, fun h => congrArg some (law.unique h)⟩
  unfold client.restrict_pattern_pair_loop
  refine total (loop_total (body := fun s : Vec domain.Atom × Std.Usize => client.restrict_pattern_pair_loop.body d.atoms q.atoms s.1 s.2)
    (fun s => s.2.val ≤ d.atoms.val.length ∧ s.1.val.length = s.2.val ∧ ∀ (j : Nat) (a b : domain.Atom), j < s.2.val →
      d.atoms.val[j]? = some a → q.atoms.val[j]? = some b → ∃ c, s.1.val[j]? = some c ∧ Narrowed a b c)
    (fun s => d.atoms.val.length - s.2.val) _ ?_ (Vec.new _, ⟨0, by decide⟩) ⟨Nat.zero_le _, rfl, fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    (by change d.atoms.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro ⟨out, i⟩ ⟨le, size, done⟩
  dsimp only at le size done
  refine total_iff.mpr fun _ => ?_
  unfold client.restrict_pattern_pair_loop.body
  dsimp only
  by_cases lt : i.val < d.atoms.val.length
  case neg =>
    have h : ¬ i < Vec.len d.atoms := by change ¬ i.val < (Vec.len d.atoms).val; rwa [alloc.vec.Vec.len_val]
    simp only [h, ↓reduceIte]
    exact ⟨.done _, rfl, len, by dsimp only; omega, fun j a b x y => done j a b (by have := (List.getElem?_eq_some_iff.mp x).1; omega) x y⟩
  have h : i < Vec.len d.atoms := by change i.val < (Vec.len d.atoms).val; rwa [alloc.vec.Vec.len_val]
  have x := List.getElem?_eq_getElem lt
  have y := List.getElem?_eq_getElem (len ▸ lt)
  have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
  simp only [h, ↓reduceIte, SchemaRules.index_known x, SchemaRules.index_known y, bind_ok]
  generalize d.atoms.val[i.val] = a at x
  generalize q.atoms.val[i.val]'(len ▸ lt) = b at y
  have grow (c : domain.Atom) (n : Narrowed a b c) (j : Nat) (a' b' : domain.Atom) (small : j < i.val + 1) (x' : d.atoms.val[j]? = some a')
      (y' : q.atoms.val[j]? = some b') : ∃ c', (out.val ++ [c])[j]? = some c' ∧ Narrowed a' b' c' := by
    by_cases old : j < i.val
    · rw [List.getElem?_append_left (by omega)]; exact done j a' b' old x' y'
    · have : j = i.val := by omega
      subst this
      cases x.symm.trans x'; cases y.symm.trans y'
      exact ⟨c, by rw [List.getElem?_append_right (by omega), size, Nat.sub_self]; rfl, n⟩
  have push (c : domain.Atom) := alloc.vec.Vec.push_of_lt out c (by omega)
  cases a with
  | Id v => cases b with
    | Literal w =>
      simp only [textClone, bind_ok, push, add]
      exact ⟨.cont (_, _), rfl, ⟨by dsimp only; omega, by simp [size], grow _ (.chosen v w)⟩, by dsimp only; omega⟩
    | Id u =>
      simp only [textClone, bind_ok, push, add]
      exact ⟨.cont (_, _), rfl, ⟨by dsimp only; omega, by simp [size], grow _ (.open_ v u)⟩, by dsimp only; omega⟩
  | Literal v => cases b with
    | Id u => exact ⟨.done none, rfl, fun p n => by obtain ⟨c, _, n⟩ := n.2.2 _ _ _ x y; cases n⟩
    | Literal w =>
      dsimp only
      simp only [SchemaRules.ne_known, bind_ok]
      by_cases e : v = w
      · subst e
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, textClone, bind_ok, push, add]
        exact ⟨.cont (_, _), rfl, ⟨by dsimp only; omega, by simp [size], grow _ (.same v)⟩, by dsimp only; omega⟩
      · simp only [ne_eq, e, not_false_eq_true, decide_true, ↓reduceIte]
        exact ⟨.done none, rfl, fun p n => by obtain ⟨c, _, n⟩ := n.2.2 _ _ _ x y; cases n; exact e rfl⟩

theorem restrict_domain (ps : Slice domain.Pattern) (q : domain.Pattern) :
    ∃ r, client.restrict_domain ps q = .ok r ∧ ∀ c, c ∈ r.val ↔ ∃ p ∈ ps.val, Narrows p q c := by
  unfold client.restrict_domain client.restrict_domain_loop
  have fits := ps.bound
  refine total (loop_total (body := fun s : Vec domain.Pattern × Std.Usize => client.restrict_domain_loop.body ps q s.1 s.2)
    (fun s => s.2.val ≤ ps.val.length ∧ s.1.val.length ≤ s.2.val ∧ ∀ c, c ∈ s.1.val ↔ ∃ p ∈ ps.val.take s.2.val, Narrows p q c)
    (fun s => ps.val.length - s.2.val) _ ?_ (Vec.new _, ⟨0, by decide⟩) ⟨Nat.zero_le _, Nat.le_refl _, by simp⟩
    (by change ps.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro ⟨out, i⟩ ⟨le, size, mem⟩
  dsimp only at le size mem
  refine total_iff.mpr fun _ => ?_
  unfold client.restrict_domain_loop.body
  dsimp only
  by_cases lt : i.val < ps.val.length
  case neg =>
    have h : ¬ i < Slice.len ps := by change ¬ i.val < (Slice.len ps).val; rwa [Slice.len_val]
    simp only [h, ↓reduceIte]
    rw [List.take_of_length_le (by omega)] at mem
    exact ⟨.done _, rfl, mem⟩
  have h : i < Slice.len ps := by change i.val < (Slice.len ps).val; rwa [Slice.len_val]
  have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
  obtain ⟨o, run, law⟩ := restrict_pair ps.val[i.val] q
  simp only [h, ↓reduceIte, Slice.index_usize_of_lt ps i lt, bind_ok, run]
  have next (c) : (∃ p ∈ ps.val.take (i.val + 1), Narrows p q c) ↔ c ∈ out.val ∨ o = some c := by
    rw [List.take_succ_eq_append_getElem lt, mem, law]
    simp only [List.mem_append, List.mem_singleton]
    exact ⟨fun ⟨p, m, n⟩ => m.imp (fun m => ⟨p, m, n⟩) fun e => (e ▸ n : Narrows ps.val[i.val] q c), fun m => m.elim (fun ⟨p, m, n⟩ => ⟨p, .inl m, n⟩) fun n => ⟨_, .inr rfl, n⟩⟩
  cases o with
  | none =>
    simp only [bind_ok, add]
    exact ⟨.cont (_, _), rfl, ⟨by dsimp only; omega, by dsimp only; omega, fun c => by dsimp only; rw [next]; simp⟩, by dsimp only; omega⟩
  | some r =>
    simp only [bind_ok, add, alloc.vec.Vec.push_of_lt out r (by omega)]
    exact ⟨.cont (_, _), rfl, ⟨by dsimp only; omega, by simp; omega, fun c => by dsimp only; rw [next]; simp [eq_comm]⟩, by dsimp only; omega⟩

/-- The deepest name every match of the pattern is under; the root if its literals spell no name. -/
def Fixed (q : domain.Pattern) (n : name.Name) : Prop :=
  Spells (spelling (leading q.atoms.val)) n ∨ ((∀ m, ¬ Spells (spelling (leading q.atoms.val)) m) ∧ n.segments.val = [] ∧ n.path.bytes.val = [])

theorem fixed_prefix (q : domain.Pattern) (room : PlanNames.weight (leading q.atoms.val) < UScalarTy.Usize.size) :
    ∃ n, client.pattern_fixed_prefix q = .ok n ∧ Fixed q n := by
  have fits := q.atoms.bound
  have loop_ : ∃ out : Vec Std.U8, client.pattern_fixed_prefix_loop q (Vec.new Std.U8) (⟨0, by decide⟩ : Std.Usize) = .ok out ∧
      out.val = spelling (leading q.atoms.val) := by
    unfold client.pattern_fixed_prefix_loop
    refine total (loop_total (body := fun s : Vec Std.U8 × Std.Usize => client.pattern_fixed_prefix_loop.body q s.1 s.2)
      (fun s => ∃ before : List Str, before.length = s.2.val ∧ leading q.atoms.val = before ++ leading (q.atoms.val.drop s.2.val) ∧
        s.2.val ≤ q.atoms.val.length ∧ s.1.val = spelling before)
      (fun s => q.atoms.val.length - s.2.val) _ ?_ (Vec.new _, ⟨0, by decide⟩) ⟨[], rfl, rfl, Nat.zero_le _, rfl⟩
      (by change q.atoms.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
    rintro ⟨out, i⟩ ⟨before, count, split, le, spelled⟩
    dsimp only at count split le spelled
    refine total_iff.mpr fun _ => ?_
    unfold client.pattern_fixed_prefix_loop.body
    dsimp only
    by_cases lt : i.val < q.atoms.val.length
    case neg =>
      have h : ¬ i < Vec.len q.atoms := by change ¬ i.val < (Vec.len q.atoms).val; rwa [alloc.vec.Vec.len_val]
      simp only [h, ↓reduceIte]
      rw [List.drop_of_length_le (by omega)] at split
      exact ⟨.done _, rfl, by dsimp only; rw [spelled, split]; simp [leading]⟩
    have h : i < Vec.len q.atoms := by change i.val < (Vec.len q.atoms).val; rwa [alloc.vec.Vec.len_val]
    have x := List.getElem?_eq_getElem lt
    have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
    simp only [h, ↓reduceIte, SchemaRules.index_known x, bind_ok]
    rw [List.drop_eq_getElem_cons lt] at split
    generalize q.atoms.val[i.val] = a at x split
    cases a with
    | Id v => exact ⟨.done _, rfl, by dsimp only; rw [spelled, split]; simp [leading]⟩
    | Literal w =>
      have whole := split
      simp only [leading] at whole
      have total_ := PlanNames.spelling_weight before
      rw [whole, PlanNames.weight_append, PlanNames.weight_cons] at room
      have sep : ∃ mid : Vec Std.U8, (if i > (⟨0, by decide⟩ : Std.Usize) then alloc.vec.Vec.push out (⟨47, by decide⟩ : Std.U8) else .ok out) = .ok mid ∧
          mid.val = out.val ++ (if before = [] then [] else [Slash]) := by
        by_cases e : before = []
        · have : ¬ i > (⟨0, by decide⟩ : Std.Usize) := by
            change ¬ 0 < i.val; rw [← count, e]; simp
          exact ⟨out, by rw [ite_eq_right this], by simp [e]⟩
        · have : i > (⟨0, by decide⟩ : Std.Usize) := by
            change 0 < i.val; rw [← count]; exact List.length_pos_iff.mpr e
          rw [ite_eq_right e, ← spelled] at total_
          have : out.val.length + 1 < UScalarTy.Usize.size := by omega
          rw [ite_eq_left ‹i > _›, alloc.vec.Vec.push_of_lt out _ (by omega)]
          exact ⟨_, rfl, by rw [ite_eq_right e]; rfl⟩
      obtain ⟨mid, run, grown⟩ := sep
      have small : mid.val.length + w.bytes.val.length < UScalarTy.Usize.size := by
        rw [grown, List.length_append, spelled]
        by_cases e : before = []
        · subst e; simp [spelling] at room ⊢; omega
        · simp only [e, ↓reduceIte] at total_ ⊢; simp; omega
      have ext : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 mid w.bytes = .ok ⟨mid.val ++ w.bytes.val, by simpa using small⟩ :=
        alloc.vec.Vec.extend_from_slice_of_identity (fun _ _ => rfl) small rfl
      refine ⟨.cont (⟨mid.val ++ w.bytes.val, by simpa using small⟩, ⟨i.val + 1, by omega⟩), ?_, ⟨before ++ [w], by simp [count], by simp [whole], by dsimp only; omega, by
        dsimp only; rw [spelling_snoc, grown, spelled]⟩, by dsimp only; omega⟩
      by_cases pos : i > (⟨0, by decide⟩ : Std.Usize)
      · rw [ite_eq_left pos] at run
        simp only [pos, ↓reduceIte, run, bind_ok, alloc.string.String.as_bytes, ext, add]
      · rw [ite_eq_right pos] at run
        cases run
        simp only [pos, ↓reduceIte, bind_ok, alloc.string.String.as_bytes, ext, add]
  obtain ⟨out, run, spelled⟩ := loop_
  have refused : name.Name.from_bytes (⟨[], by decide⟩ : Slice Std.U8) = .ok (.Err .InvalidSegment) := rfl
  unfold client.pattern_fixed_prefix
  simp only [run, bind_ok]
  unfold Fixed
  rw [← spelled]
  by_cases e : out.val = []
  · have same : out = ⟨[], by decide⟩ := Slice.val_inj e
    subst same
    refine ⟨_, rfl, .inr ⟨fun m h => ?_, rfl, rfl⟩⟩
    have := (NameParse.success ⟨[], by decide⟩ m).mpr h
    rw [refused] at this; cases this
  · have b : alloc.vec.Vec.is_empty out = .ok false := by
      cases h : out.val with
      | nil => exact (e h).elim
      | cons => simp [alloc.vec.Vec.is_empty, h]
    obtain ⟨r, go, means⟩ := NameParse.total out
    simp only [b, bind_ok, Bool.false_eq_true, ↓reduceIte, Vec.deref_eq, go]
    cases r with
    | Ok n => exact ⟨n, rfl, .inl means⟩
    | Err err =>
      refine ⟨_, rfl, .inr ⟨fun m h => ?_, rfl, rfl⟩⟩
      have := (NameParse.success out m).mpr h
      rw [go] at this; cases this

/-! ## A wildcard -/

/-- An ALLOW claim proves the whole wildcard: it covers all of it, and no hole of it reaches a match. -/
def Spans (candidates : List domain.Pattern) (fixed : name.Name) (k : client.Claim) : Prop :=
  Covers k.region.scope fixed ∧ ∀ h ∈ k.region.holes.val, ¬ ∃ p ∈ candidates, Region.Intersects ⟨h, Vec.new _⟩ p

theorem claim_covers_query (candidates : Slice domain.Pattern) (fixed : name.Name) (k : client.Claim) (neat : Neat k.region) :
    Tests (client.claim_covers_query candidates fixed k) (Spans candidates.val fixed k) := by
  obtain ⟨b, run, law⟩ := prefixTest k.region.scope fixed
  have rest : Tests (client.claim_covers_query_loop candidates k.region.holes (⟨0, by decide⟩ : Std.Usize))
      (∀ h ∈ k.region.holes.val, ¬ ∃ p ∈ candidates.val, Region.Intersects ⟨h, Vec.new _⟩ p) := by
    have empty : (Array.to_slice (Std.Array.empty name.Name) : Slice name.Name) = Vec.new _ := Slice.val_inj rfl
    refine index_all k.region.holes _ _ (fun i h => ?_) fun i hole h m at_ => ?_
    · have h : ¬ i < Vec.len k.region.holes := h
      simp only [client.claim_covers_query_loop.body, h, ↓reduceIte]
    · have h : i < Vec.len k.region.holes := h
      obtain ⟨d, go, l⟩ := region_has_name_patterns candidates hole (Vec.new _) (neat.holes _ m) (by simp) (by simp)
      refine ⟨!d, by rw [← l]; cases d <;> simp, ?_⟩
      simp only [client.claim_covers_query_loop.body, h, ↓reduceIte, alloc.vec.Vec.index_usize_eq, Vec.deref_eq, at_, bind_ok, lift, empty,
        client.region_intersects_patterns, go]
      cases d <;> rfl
  unfold client.claim_covers_query
  simp only [run, bind_ok]
  cases b with
  | false => exact ⟨false, rfl, no fun h => Bool.noConfusion (law.mpr h.1)⟩
  | true =>
    obtain ⟨d, go, l⟩ := rest
    exact ⟨d, go, l.trans ⟨fun h => ⟨law.mp rfl, h⟩, And.right⟩⟩

theorem wildcard_allowed (live : Slice client.Claim) (candidates : Slice domain.Pattern) (fixed : name.Name) (neat : ∀ k ∈ live.val, Neat k.region) :
    Tests (client.wildcard_allowed live candidates fixed (⟨0, by decide⟩ : Std.Usize)) (∃ k ∈ live.val, k.kind = .Allow ∧ Spans candidates.val fixed k) :=
  kind_scan live .Allow _ (client.claim_covers_query candidates fixed) (Spans candidates.val fixed) (fun k m => claim_covers_query candidates fixed k (neat k m))
    (fun i h => by simp only [client.wildcard_allowed_loop.body, h, ↓reduceIte])
    fun i k h at_ => by simp only [client.wildcard_allowed_loop.body, h, ↓reduceIte, at_, bind_ok]

/-- A claim applies at some name the wildcard stands for. -/
def Touches (candidates : List domain.Pattern) (k : client.Claim) : Prop := ∃ p ∈ candidates, Region.Intersects k.region p

theorem wildcard_denied (live : Slice client.Claim) (candidates : Slice domain.Pattern) (neat : ∀ k ∈ live.val, Neat k.region) :
    Tests (client.wildcard_denied live candidates (⟨0, by decide⟩ : Std.Usize)) (∃ k ∈ live.val, k.kind = .Deny ∧ Touches candidates.val k) := by
  refine kind_scan live .Deny _ (client.claim_hits_wildcard_region candidates) (Touches candidates.val) (fun k m => ?_)
    (fun i h => by simp only [client.wildcard_denied_loop.body, h, ↓reduceIte])
    fun i k h at_ => by simp only [client.wildcard_denied_loop.body, h, ↓reduceIte, at_, bind_ok]
  have n := neat k m
  exact region_has_name_patterns candidates k.region.scope k.region.holes n.scope n.holes (by have := n.few; omega)

/-- An ALLOW and a DENY both apply at some name the wildcard stands for. -/
def Clash (candidates : List domain.Pattern) (A : client.Claim → Prop) : Prop :=
  ∃ k, A k ∧ k.kind = .Allow ∧ ∃ l, A l ∧ l.kind = .Deny ∧ Meet candidates k.region l.region

theorem claims_conflict (all : Slice client.Claim) (candidates : Slice domain.Pattern) (neat : ∀ k ∈ all.val, Neat k.region) :
    Tests (client.claims_conflict candidates all) (Clash candidates.val (· ∈ all.val)) := by
  refine kind_scan all .Allow _ (fun k => client.allow_conflicts_with_denies candidates k all (⟨0, by decide⟩ : Std.Usize))
    (fun k => ∃ l ∈ all.val, l.kind = .Deny ∧ Meet candidates.val k.region l.region) (fun k m => ?_)
    (fun i h => by simp only [client.claims_conflict_loop.body, h, ↓reduceIte])
    fun i k h at_ => by simp only [client.claims_conflict_loop.body, h, ↓reduceIte, at_, bind_ok]
  exact kind_scan all .Deny _ (fun l => client.regions_overlap_domain candidates k.region l.region) (fun l => Meet candidates.val k.region l.region)
    (fun l m' => overlap candidates k.region l.region (neat k m) (neat l m'))
    (fun i h => by simp only [client.allow_conflicts_with_denies_loop.body, h, ↓reduceIte])
    fun i l h at_ => by simp only [client.allow_conflicts_with_denies_loop.body, h, ↓reduceIte, at_, bind_ok]

/-- What the winning snapshot proves about every name a wildcard stands for: ALLOW for all of them, or DENY for some. -/
def SweepVerdict (candidates : List domain.Pattern) (fixed : name.Name) (A L : client.Claim → Prop) : client.Verdict → Prop :=
  Pick (Clash candidates A) (· = .Unloaded) <| Pick (∃ k, L k ∧ k.kind = .Allow ∧ Spans candidates fixed k) (· = .Allow) <|
    Pick (∃ k, L k ∧ k.kind = .Deny ∧ Touches candidates k) (· = .DenyPolicy) (· = .Unloaded)

def SweepFinding (cat : descriptor.Catalog) (h : List client.Frame) (key : Str) (q : domain.Pattern) (now : freshness.Timestamp)
    (maximum : context.Profile) (out : Finding) : Prop :=
  ∃ ps cs w fixed, Patterns cat key ps ∧ (∀ c, c ∈ cs ↔ ∃ p ∈ ps, Narrows p q c) ∧ Winner h (.Target (.Wildcard q)) w ∧ Fixed q fixed ∧
    Pick (cs = []) (· = (.Unloaded, none))
      (match w with
        | none => fun out : Finding => out = (.Unloaded, none)
        | some t => fun out : Finding => out.2 = some t ∧ SweepVerdict cs fixed
            (Says (fun _ => True) h t (.Target (.Wildcard q)) key) (Says (Live now maximum) h t (.Target (.Wildcard q)) key) out.1) out

theorem Says.neat {P h t f key k} (clean : Clean h) (s : Says P h t f key k) : Neat k.region := by
  obtain ⟨_, fr, c, _, e, e', _, m, _⟩ := s
  exact clean.neat c (List.mem_flatMap.mpr ⟨fr, List.mem_of_getElem? e, List.mem_of_getElem? e'⟩) k m

theorem evaluate_wildcard (s : client.Advice) (clean : Clean s.history.val) (key : Str) (q : domain.Pattern)
    (room : PlanNames.weight (leading q.atoms.val) < UScalarTy.Usize.size) (now : freshness.Timestamp) (maximum : context.Profile) :
    ∃ out, client.Advice.evaluate_target s key (.Wildcard q) now maximum = .ok out ∧
      SweepFinding s.catalog s.history.val key q now maximum out := by
  obtain ⟨ps, look, pats⟩ := target_patterns s.catalog key
  obtain ⟨cs, narrow, cands⟩ := restrict_domain ps q
  obtain ⟨w, win, won⟩ := winning_slot s (.Target (.Wildcard q)) clean.replies
  obtain ⟨fixed, fix_, fixedLaw⟩ := fixed_prefix q room
  have clone : client.QueryTarget.Insts.CoreCloneClone.clone (.Wildcard q) = .ok (.Wildcard q) := by
    simp only [client.QueryTarget.Insts.CoreCloneClone.clone, Alternation.pattern_same, bind_ok]
  suffices h : ∃ out, client.Advice.evaluate_target s key (.Wildcard q) now maximum = .ok out ∧ Pick (cs.val = []) (· = (.Unloaded, none))
      (match w with
        | none => fun out : Finding => out = (.Unloaded, none)
        | some t => fun out : Finding => out.2 = some t ∧ SweepVerdict cs.val fixed
            (Says (fun _ => True) s.history.val t (.Target (.Wildcard q)) key) (Says (Live now maximum) s.history.val t (.Target (.Wildcard q)) key) out.1) out from
    h.imp fun out ⟨run, law⟩ => ⟨run, ps.val, cs.val, w, fixed, pats, cands, won, fixedLaw, law⟩
  unfold client.Advice.evaluate_target
  simp only [look, bind_ok, narrow]
  by_cases e : cs.val = []
  · have b : alloc.vec.Vec.is_empty cs = .ok true := by simp [alloc.vec.Vec.is_empty, e]
    simp only [b, bind_ok, ↓reduceIte]
    exact ⟨_, rfl, .inl ⟨e, rfl⟩⟩
  have b : alloc.vec.Vec.is_empty cs = .ok false := by
    cases h : cs.val with
    | nil => exact (e h).elim
    | cons => simp [alloc.vec.Vec.is_empty, h]
  simp only [b, bind_ok, Bool.false_eq_true, ↓reduceIte, clone, win]
  cases w with
  | none => exact ⟨_, rfl, .inr ⟨e, rfl⟩⟩
  | some t =>
  obtain ⟨latest, newest, size, found⟩ := latest_contexts s.history t (.Target (.Wildcard q)) clean.replies
    (by have := clean.many; omega)
  obtain ⟨all, gather, are⟩ := claims_for_latest clean key size found
  obtain ⟨live, alive, lives⟩ := live_claims s clean key now maximum size found
  obtain ⟨b1, r1, l1⟩ := claims_conflict all cs fun k m => ((are k).mp m).neat clean
  obtain ⟨b2, r2, l2⟩ := wildcard_allowed live cs fixed fun k m => ((lives k).mp m).neat clean
  obtain ⟨b3, r3, l3⟩ := wildcard_denied live cs fun k m => ((lives k).mp m).neat clean
  simp only [are, lives] at l1 l2 l3
  have law : ∃ v, (if b1 = true then client.Verdict.Unloaded else if b2 = true then .Allow else if b3 = true then .DenyPolicy else .Unloaded) = v ∧
      SweepVerdict cs.val fixed (Says (fun _ => True) s.history.val t (.Target (.Wildcard q)) key)
        (Says (Live now maximum) s.history.val t (.Target (.Wildcard q)) key) v := by
    refine ⟨_, rfl, ?_⟩
    unfold SweepVerdict Pick
    rw [← l1, ← l2, ← l3]
    cases b1 <;> cases b2 <;> cases b3 <;> simp
  obtain ⟨v, eq, law⟩ := law
  refine ⟨(v, some t), ?_, .inr ⟨e, rfl, law⟩⟩
  subst eq
  simp only [newest, bind_ok, Vec.deref_eq, gather, r1]
  cases b1 <;> cases b2 <;> cases b3 <;> simp [alive, fix_, r2, r3]

end AuthzProof.Advice
