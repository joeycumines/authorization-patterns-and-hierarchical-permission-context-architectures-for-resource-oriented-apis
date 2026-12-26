module
public import AuthzProof.AliasViews
public import AuthzProof.PendingNames

/-! §4.3. One name under two sets of aliases. In one the name leads where the caller may not see. In the other the same prefixes lead nowhere. What the
    binder reads of the name is the same in both, except that the first also says where the name led. -/

@[expose] public section
open Aeneas.Bounded authz alloc.vec
set_option linter.deprecated.syntax false
set_option autoImplicit false
set_option linter.unusedVariables false

namespace AuthzProof.AliasViews
open PlanNames PlanPlaces PlanAddress RequestAddress AddressBindingRanges NameBytes NameParse
open PlanNames (Targets VerifiedEffect)
open Binder (AddressRead)
open SchemaRules (SmallBinding)

/-- No part of a name has a slash in it. -/
theorem split_free {a : Std.U8} (l : List Std.U8) : ∀ x ∈ l.splitOn a, a ∉ x := by
  suffices go : ∀ (l acc : List Std.U8), a ∉ acc → ∀ x ∈ l.splitOnPPrepend (· == a) acc, a ∉ x from by
    rw [List.splitOn_eq_splitOnP, ← List.splitOnPPrepend_nil_right]; exact go l [] List.not_mem_nil
  intro l
  induction l with
  | nil => intro acc free x m; rw [List.splitOnPPrepend_nil] at m; cases List.mem_singleton.mp m; simpa using free
  | cons c l ih =>
    intro acc free x m
    by_cases hit : c = a
    · rw [List.splitOnPPrepend_cons_pos (by simpa using hit)] at m
      rcases List.mem_cons.mp m with rfl | m
      · simpa using free
      · exact ih [] List.not_mem_nil x (by rwa [List.splitOnPPrepend_nil_right])
    · rw [List.splitOnPPrepend_cons_neg (by simpa using hit)] at m
      exact ih (c :: acc) (fun m => (List.mem_cons.mp m).elim (fun e => hit e.symm) free) x m

/-! ## What the caller may know of a name -/

section
variable {entries : Slice alias.Alias} {parts : List Str} {r : alias.Resolution}

/-- It consists of segments that the caller wrote and segments of targets that the caller may see. -/
theorem known_from (targets : Targets (.Verified entries)) (h : Resolved (.Verified entries) parts r) : ∀ t ∈ r.known.val, t ∈ parts ∨ Segment t.bytes.val := by
  induction h with
  | initial => exact nofun
  | @next written s prior appended known out _ _ eq step ih =>
    have keep : ∀ t ∈ known.val, t ∈ written ++ [s] ∨ Segment t.bytes.val := fun t m => by
      rw [eq] at m
      rcases List.mem_append.mp m with m | m
      · exact (ih t m).imp_left (List.mem_append_left _)
      · exact .inl (List.mem_append_right _ m)
    rcases step_effect step with same | ⟨a, ma, effect⟩
    · rw [same]; exact keep
    cases a with
    | Resolved n t v =>
      have told := effect.shows_
      unfold PlanNames.Shows at told
      split at told
      · rw [told.1]; exact fun x m => .inr ((NameBytes.limits (targets n t v ma)).2.2.2 x m).1
      · rw [told.1]; exact keep
    | Missing n => rw [effect.known]; exact keep

/-- What may still be anything has no wildcard before it: an alias is a name, so no prefix with a wildcard in it is one. -/
theorem open_plain (targets : Targets (.Verified entries)) (names : ∀ a ∈ entries.val, Canonical (Alias.Spelling a)) (h : Resolved (.Verified entries) parts r) : (Dash ∈ parts → Dash ∈ r.segments.val) ∧
    ∀ i ∈ r.open.val.map UScalar.val, i < r.known.val.length ∧ Dash ∉ r.known.val.take (i + 1) := by
  induction h with
  | initial => exact ⟨nofun, nofun⟩
  | @next written s prior appended known out before eq eq' step ih =>
    have later : ∀ i ∈ prior.open.val.map UScalar.val, i < known.val.length ∧ Dash ∉ known.val.take (i + 1) := fun i m => by
      obtain ⟨lt, no⟩ := ih.2 i m
      rw [eq', List.length_append, List.take_append_of_le_length lt]
      exact ⟨by omega, no⟩
    unfold PlanNames.Step at step
    obtain ⟨_ | a, first, effect⟩ := step
    · rw [show out = _ from effect]
      refine ⟨fun m => ?_, later⟩
      change _ ∈ appended.val
      rw [eq]
      exact List.mem_append.mpr ((List.mem_append.mp m).imp_left ih.1)
    have clean : Dash ∉ written ++ [s] := by
      have named := canonical_plain (names a (Scan.First.mem (P := fun a => PlanNames.Matches (Alias.Spelling a) _ _) first))
      intro m
      rcases (show PlanNames.Matches (Alias.Spelling a) _ _ from first.1) with e | e
      · exact named (e ▸ m)
      · refine named ?_
        rw [e]
        change _ ∈ appended.val
        rw [eq]
        exact List.mem_append.mpr ((List.mem_append.mp m).imp_left ih.1)
    have free : Dash ∉ known.val := fun m => by
      rw [eq'] at m
      rcases List.mem_append.mp m with m | m
      · exact (known_from targets before _ m).elim (fun m => clean (List.mem_append_left _ m)) dash_invalid
      · exact clean (List.mem_append_right _ m)
    have wider {gaps : Vec Std.Usize} (g : Gap prior.open known gaps) : ∀ i ∈ gaps.val.map UScalar.val, i < known.val.length ∧ Dash ∉ known.val.take (i + 1) := fun i m => by
      rw [show gaps.val.map UScalar.val = _ from g] at m
      rcases List.mem_append.mp m with m | m
      · exact later i m
      · cases List.mem_singleton.mp m
        exact ⟨by rw [eq', List.length_append]; simp, fun m => free (List.mem_of_mem_take m)⟩
    refine ⟨fun m => (clean m).elim, ?_⟩
    cases a with
    | Resolved n t v =>
      have told := effect.shows_
      unfold PlanNames.Shows at told
      split at told
      · rename_i all; rw [told.2, show prior.open.val = [] from all.2]; exact nofun
      · rw [told.1]; exact wider told.2
    | Missing n => rw [effect.known]; exact wider effect.gap
end

/-- A name with no wildcard in it is not on one. -/
theorem plain_located {b : descriptor.Binding} {ss : List Str} {q} (small : SmallBinding b) (some_ : ss ≠ []) (text : ∀ t ∈ ss, Utf8Valid t.bytes.val)
    (whole : ∀ t ∈ ss, Slash ∉ NameFields.octets t) (plain : Dash ∉ ss) (loc : PlanPlaces.Located b (spelling ss) (.Wildcard q)) : False := by
  have split := List.splitOn_intercalate Slash (ls := ss.map NameFields.octets) (by simpa only [List.forall_mem_map] using whole) (by simpa using some_)
  have again := loc
  unfold PlanPlaces.Located at loc
  split at loc
  · cases loc
  rename_i size
  split at loc
  · split at loc
    · unfold RootParent at loc; split at loc <;> cases loc
    · cases loc
  split at loc
  · obtain ⟨n, _, placed⟩ := loc
    unfold Concrete at placed
    split at placed <;> cases placed
  · obtain ⟨parts, ⟨eq, _⟩, ⟨p, _, first, narrow, _⟩ | ⟨bad, _⟩⟩ := loc
    · cases (List.map_inj_right (fun _ _ => NameParse.str_ext)).mp (eq.trans split)
      have ord : ∀ t ∈ ss, Ordinary t := fun t m => by
        obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m
        have lens := Narrowed.lengths narrow
        obtain ⟨_, _, one⟩ := narrowed_at narrow (List.getElem?_eq_getElem (l := p.atoms.val) (i := i) (by omega)) (List.getElem?_eq_getElem lt)
        exact (narrow_left one).elim (fun h => (plain (h.1 ▸ m)).elim) fun h => .inr h.2.1
      rcases located_fits first.mem (small.brief p first.mem) some_ ord text (Nat.le_of_not_lt size) narrow again with ⟨_, e, _⟩ | ⟨_, _, _, _, _, dash⟩
      · cases e
      · exact plain dash
    · cases bad

/-! ## Reading one name -/

/-- §4.3. Two sets of aliases say the same of this name, except that some prefix leads nowhere in the first and, in the second, to a target that the caller
    may not see. -/
def Unshown (unknown hidden : Slice alias.Alias) (s : Str) : Prop :=
  ∀ parts : List Str, parts.map NameFields.octets = s.bytes.val.splitOn Slash → parts.length ≤ 256 →
    ∀ r r', Resolved (.Verified unknown) parts r → Resolved (.Verified hidden) parts r' →
      if r.open.val = [] then r' = r else r'.known = r.known ∧ r'.open = r.open ∧ r.missing.val ≠ []

theorem resolved_bare {aliases parts r} (none_ : EmptyAliases aliases) (h : Resolved aliases parts r) : r.open.val = [] ∧ r.indirect = false := by
  induction h with
  | initial => exact ⟨rfl, rfl⟩
  | next _ _ _ step ih =>
    rcases step_effect step with same | effect
    · rw [same]; exact ih
    · cases aliases with
      | Verified entries => obtain ⟨a, ma, _⟩ := effect; rw [show entries.val = [] from none_] at ma; cases ma
      | Advisory hints => obtain ⟨a, ma, _⟩ := effect; rw [show hints.val = [] from none_] at ma; cases ma

/-- A name that is not too long or too deep is read as its parts resolve, whether or not there is any alias. -/
theorem read_settled {b : descriptor.Binding} {s : Str} {aliases x} (valid : Utf8Valid s.bytes.val) (targets : Targets aliases) (fits : s.bytes.val.length ≤ 65536)
    {parts : List Str} (bytes : parts.map NameFields.octets = s.bytes.val.splitOn Slash) (few : parts.length ≤ 256) (h : AddressRead b s aliases x) :
    ∃ r, Resolved aliases parts r ∧ Settles b aliases r x := by
  obtain ⟨supplied, _, bytes', wt, utf8⟩ := PlanNames.parts_exact s valid fits
  cases (List.map_inj_right (fun _ _ => NameParse.str_ext)).mp (bytes'.trans bytes.symm)
  change ResolvedName b s.bytes.val aliases x at h
  unfold ResolvedName at h
  split at h <;> rename_i direct
  · obtain ⟨r, _, res, _⟩ := PlanNames.resolve_exact aliases targets supplied (by omega) few utf8
    have none_ := direct.resolve_right (Nat.not_lt.mpr fits)
    obtain ⟨segs, gaps, known⟩ := resolved_plain none_ res
    obtain ⟨shut, plain⟩ := resolved_bare none_ res
    refine ⟨r, res, ?_⟩
    unfold Settles
    rw [ite_eq_left shut, plain, gaps]
    refine ⟨h.2.1, h.1, h.2.2.1, ?_⟩
    unfold Routed
    rw [ite_eq_right (by rw [known]; exact Bool.noConfusion), ite_eq_left gaps, segs]
    have : spelling supplied.val = s.bytes.val := by unfold spelling; rw [bytes]; exact List.intercalate_splitOn Slash
    rw [this]; exact h.2.2.2
  · obtain ⟨parts', bytes', h⟩ := h
    cases (List.map_inj_right (fun _ _ => NameParse.str_ext)).mp (bytes'.trans bytes.symm)
    rw [ite_eq_right (Nat.not_lt.mpr few)] at h
    exact h

theorem read_deep {b : descriptor.Binding} {s : Str} {aliases x} (small : SmallBinding b) {parts : List Str} (bytes : parts.map NameFields.octets = s.bytes.val.splitOn Slash)
    (deep : 256 < parts.length) (h : AddressRead b s aliases x) : x = ⟨.Unbound, none, false, false⟩ := by
  change ResolvedName b s.bytes.val aliases x at h
  unfold ResolvedName at h
  obtain ⟨address, hidden, indirect, missing⟩ := x
  split at h
  · obtain ⟨i, e, m, loc⟩ := h
    cases i; cases e; cases m
    rw [show address = _ from deep_unbound small bytes deep loc]
  · obtain ⟨parts', bytes', h⟩ := h
    cases (List.map_inj_right (fun _ _ => NameParse.str_ext)).mp (bytes'.trans bytes.symm)
    rw [ite_eq_left deep] at h
    obtain ⟨i, e, m, loc⟩ := h
    cases i; cases e; cases m; cases loc; rfl

/-- **One name, read both ways.** Either nothing tells the two readings apart, or the second says where the name led and, beside it, what the first says. -/
theorem veiled_reading {unknown hidden : Slice alias.Alias} (mine : Targets (.Verified unknown)) (theirs : Targets (.Verified hidden))
    (names : ∀ a ∈ unknown.val, Canonical (Alias.Spelling a)) {b : descriptor.Binding} (small : SmallBinding b) {s : Str} (valid : Utf8Valid s.bytes.val)
    (same : Unshown unknown hidden s) {x y} (hx : AddressRead b s (.Verified unknown) x) (hy : AddressRead b s (.Verified hidden) y) :
    x.hidden = none ∧ y.indirect = x.indirect ∧ (y = x ∨ y.hidden = some x.address ∧ ∀ q, x.address ≠ .Wildcard q) := by
  by_cases long : 65536 < s.bytes.val.length
  · change ResolvedName b s.bytes.val _ x at hx
    change ResolvedName b s.bytes.val _ y at hy
    unfold ResolvedName at hx hy
    rw [ite_eq_left (.inr long)] at hx hy
    obtain ⟨address, _, _, _⟩ := x
    obtain ⟨address', _, _, _⟩ := y
    obtain ⟨i, e, m, loc⟩ := hx
    obtain ⟨i', e', m', loc'⟩ := hy
    cases i; cases e; cases m; cases i'; cases e'; cases m'
    exact ⟨rfl, rfl, .inl (by rw [show address' = address from loc'.unique loc])⟩
  have fits := Nat.le_of_not_lt long
  obtain ⟨parts, _, bytes, weight_, utf8⟩ := PlanNames.parts_exact s valid fits
  by_cases deep : 256 < parts.val.length
  · rw [read_deep small bytes deep hx, read_deep small bytes deep hy]; exact ⟨rfl, rfl, .inl rfl⟩
  have few := Nat.le_of_not_lt deep
  obtain ⟨r, res, hx⟩ := read_settled valid mine fits bytes few hx
  obtain ⟨r', res', hy⟩ := read_settled valid theirs fits bytes few hy
  have told := same parts.val bytes few r r' res res'
  split at told <;> rename_i shut
  · subst told
    cases (show Settles b (.Verified unknown) r' y from hy).unique hx
    unfold Settles at hx
    rw [ite_eq_left shut] at hx
    exact ⟨hx.1, rfl, .inl rfl⟩
  obtain ⟨known, open_, miss⟩ := told
  unfold Settles at hx hy
  rw [ite_eq_right shut] at hx
  rw [ite_eq_right (by rw [open_]; exact shut)] at hy
  obtain ⟨absent, cand, sought, shape⟩ := hx
  obtain ⟨absent', cand', sought', shape'⟩ := hy
  rw [known, open_] at cand'
  cases cand'.unique cand
  rw [ite_eq_right miss] at shape
  obtain ⟨at_, plain, gone⟩ := shape
  refine ⟨plain, sought'.trans sought.symm, ?_⟩
  have alike (h : y.address = absent ∧ y.hidden = none ∧ y.missing = true) : y = x := by
    obtain ⟨_, _, _, _⟩ := x
    obtain ⟨_, _, _, _⟩ := y
    obtain ⟨a, b, c⟩ := h
    cases a; cases b; cases c; cases at_; cases plain; cases gone; cases sought; cases sought'; rfl
  split at shape'
  case isFalse => exact .inl (alike shape')
  obtain ⟨found, _, shape'⟩ := shape'
  split at shape'
  · exact .inl (alike shape')
  refine .inr ⟨by rw [at_]; exact shape'.2.1, fun q e => ?_⟩
  rw [at_] at e; subst e
  rcases cand with ⟨_, _, _, _, _, bad⟩ | ⟨_, _, _, _, _, ranges⟩
  · cases bad
  unfold OnRanges at ranges
  split at ranges
  · rw [ite_eq_right Bool.noConfusion] at ranges; obtain ⟨_, bad, _⟩ := ranges; cases bad
  split at ranges <;> rename_i last
  · obtain ⟨_, i, one, end_⟩ := last
    have ⟨_, clean⟩ := (open_plain mine names res).2 i.val (by rw [one]; simp)
    rw [end_, List.take_length] at clean
    obtain ⟨_, _, res', bounds⟩ := PlanNames.resolve_exact _ mine parts (by omega) few utf8
    cases res.unique res'
    refine plain_located small (fun e => by rw [e] at end_; simp at end_) (fun t m => ?_) (fun t m => ?_) clean ranges
    · exact bounds.shown.utf8 t m
    · refine (known_from mine res t m).elim (fun m => ?_) fun seg => ordinary_free (.inr seg)
      exact split_free _ _ (bytes ▸ List.mem_map.mpr ⟨t, m, rfl⟩)
  · obtain ⟨_, bad, _⟩ := ranges; cases bad

/-! ## Every name of a call -/

/-- What a check is on when its name leads nowhere is `v`. When the name leads where the caller may not see, the check is on `w` and keeps `v` as `h`,
    unless both are the same resource. -/
def Veil (_ : Str) (v w : request.Address) (h : Option request.Address) : Prop := h = none ∧ v = w ∨ h = some v ∧ ∀ q, v ≠ .Wildcard q

/-- With no text there is no name to look up. -/
theorem unshown_empty {unknown hidden : Slice alias.Alias} (names : ∀ a ∈ unknown.val, Canonical (Alias.Spelling a))
    (names' : ∀ a ∈ hidden.val, Canonical (Alias.Spelling a)) : Unshown unknown hidden (Str.ofBytes []) := by
  have bare {entries : Slice alias.Alias} (names : ∀ a ∈ entries.val, Canonical (Alias.Spelling a)) {t : Str} (none_ : t.bytes.val = []) {parts r}
      (e : parts = [t]) (h : Resolved (.Verified entries) parts r) : r.segments.val = [t] ∧ r.known.val = [t] ∧ r = {PlanNames.Initial with segments := r.segments, known := r.known} := by
    cases h with
    | initial => cases e
    | @next written s prior appended known out before eq eq' step =>
      obtain ⟨rfl, rfl⟩ : written = [] ∧ s = t := by
        cases written with
        | nil => exact ⟨rfl, List.singleton_inj.mp e⟩
        | cons _ _ => simp at e
      have fresh {parts prior} (e : parts = []) (h : Resolved (.Verified entries) parts prior) : prior = PlanNames.Initial := by
        cases h with
        | initial => rfl
        | next => simp at e
      cases fresh rfl before
      · 
        have one : appended.val = [s] := eq
        have one' : known.val = [s] := eq'
        unfold PlanNames.Step at step
        obtain ⟨_ | a, first, effect⟩ := step
        · rw [show r = _ from effect]; exact ⟨one, one', rfl⟩
        · have seg := (NameBytes.limits (names a (Scan.First.mem (P := fun a => PlanNames.Matches (Alias.Spelling a) _ _) first))).2.2.2 s (by
            rcases (show PlanNames.Matches (Alias.Spelling a) _ _ from first.1) with e | e
            · rw [e]; exact List.mem_singleton_self _
            · rw [e]; change _ ∈ appended.val; rw [one]; exact List.mem_singleton_self _)
          exact (seg.1.1 none_).elim
  intro parts bytes _ r r' res res'
  have split : (Str.ofBytes [] : Str).bytes.val.splitOn Slash = [[]] := List.splitOn_nil _
  rw [split] at bytes
  obtain ⟨t, rfl, empty⟩ := List.map_eq_singleton_iff.mp bytes
  have none_ : t.bytes.val = [] := empty
  obtain ⟨a, b, c⟩ := bare names none_ rfl res
  obtain ⟨a', b', c'⟩ := bare names' none_ rfl res'
  rw [ite_eq_left (by rw [c]; rfl), c, c', Slice.val_inj (a'.trans a.symm), Slice.val_inj (b'.trans b.symm)]

theorem wildcard_source {b : descriptor.Binding} {a q} (h : Targeted b a (.Wildcard q)) : ∃ p, a = .Wildcard p := by
  unfold Targeted at h
  split at h
  · cases h
  · obtain ⟨parents, _, h⟩ := h
    unfold Projected at h
    split at h
    · obtain ⟨_, _, _, h⟩ := h
      unfold Concrete at h
      split at h <;> cases h
    · exact ⟨_, rfl⟩
    · obtain ⟨_, bad, _⟩ := h; cases bad
    all_goals cases h
  all_goals exact ⟨_, h.symm⟩

/-- **Both views of every name a call may supply.** -/
theorem veil_views {unknown hidden : Slice alias.Alias} (mine : Targets (.Verified unknown)) (theirs : Targets (.Verified hidden))
    (names : ∀ a ∈ unknown.val, Canonical (Alias.Spelling a)) (names' : ∀ a ∈ hidden.val, Canonical (Alias.Spelling a)) :
    PlanPairs.Views True Veil (fun s => Utf8Valid s.bytes.val ∧ Unshown unknown hidden s) (.Verified unknown) (.Verified hidden) where
  sought _ b small s spoken x y hx hy := by
    have ⟨valid, same⟩ : Utf8Valid s.bytes.val ∧ Unshown unknown hidden s := spoken.elim (fun e => e ▸ ⟨.nil, unshown_empty names names'⟩) id
    have ⟨open_, sought, _⟩ := veiled_reading mine theirs names small valid same hx hy
    exact ⟨sought.symm, open_⟩
  unbound _ := .inl ⟨rfl, rfl⟩
  root _ h only := by
    cases h with
    | none => exact .inl ⟨rfl, rfl⟩
    | some a => cases only a rfl; exact .inr ⟨rfl, nofun⟩
  made b small s spoken x y hx hy v w h tv tw th := by
    obtain ⟨_, _, same | ⟨kept, plain⟩⟩ := veiled_reading mine theirs names small spoken.1 spoken.2 hx hy
    · subst same
      rename_i open_ _
      rw [open_] at th
      exact .inl ⟨th, tv.unique tw⟩
    · rw [kept] at th
      obtain ⟨t, there, eq⟩ := th
      cases there.unique tv
      rw [eq]
      unfold Differing
      by_cases one : OneName w v
      · rw [ite_eq_left one]
        refine .inl ⟨rfl, ?_⟩
        have real {a t} (honest : Real a) (h : Targeted b a t) : Real t := by
          obtain ⟨_, _, law, real⟩ := target_address_exact b _ honest
          exact h.unique law ▸ real
        have rv := real (Binder.address_real hx).real tv
        have rw_ := real (Binder.address_real hy).real tw
        have ⟨n, n', at_, at', path⟩ : ∃ n n', w = .Concrete n ∧ v = .Concrete n' ∧ n.path = n'.path := by
          cases w <;> cases v <;> first | exact ⟨_, _, rfl, rfl, one⟩ | exact (show False from one).elim
        subst at_; subst at'
        exact congrArg _ (Enforcement.path_names rv rw_ path.symm)
      · rw [ite_eq_right one]
        refine .inr ⟨rfl, fun q e => ?_⟩
        obtain ⟨p, at_⟩ := wildcard_source (e ▸ tv)
        exact plain p at_

/-! ## A host that says less -/

/-- The first list has nothing where the second leads to a target that the caller may not see. Otherwise they are the same. -/
def Swapped (unknown hidden : List alias.Alias) : Prop :=
  List.Forall₂ (fun x y => x = y ∧ (∀ n t v, x = .Resolved n t v → PlanNames.Visible v = true) ∨ ∃ n t v, x = .Missing n ∧ y = .Resolved n t v ∧ PlanNames.Visible v = false) unknown hidden

/-- Each alias is spelled as the caller wrote it, not under the target of another one. -/
def AsWritten (entries : List alias.Alias) : Prop :=
  ∀ x ∈ entries, ∀ n t v, .Resolved n t v ∈ entries → ¬ t.segments.val <+: (Alias.Spelling x).segments.val

section
variable {entries : Slice alias.Alias} {written segs : List Str}

/-- The name read so far is what was written, or it starts with some target. -/
def Rooted (entries : List alias.Alias) (written segs : List Str) : Prop :=
  segs = written ∨ ∃ n t v, alias.Alias.Resolved n t v ∈ entries ∧ t.segments.val <+: segs

theorem Rooted.next {s} (h : Rooted entries.val written segs) : Rooted entries.val (written ++ [s]) (segs ++ [s]) := by
  rcases h with rfl | ⟨n, t, v, m, under⟩
  · exact .inl rfl
  · exact .inr ⟨n, t, v, m, under.trans (List.prefix_append ..)⟩

theorem Rooted.matches (h : Rooted entries.val written segs) (own : AsWritten entries.val) {x} (m : x ∈ entries.val) :
    PlanNames.Matches (Alias.Spelling x) written segs ↔ (Alias.Spelling x).segments.val = written := by
  refine ⟨fun hit => hit.elim id fun e => ?_, .inl⟩
  rcases h with rfl | ⟨n, t, v, mt, under⟩
  · exact e
  · exact (own x m n t v mt (e ▸ under)).elim

theorem resolved_rooted {parts r} (h : Resolved (.Verified entries) parts r) : Rooted entries.val parts r.segments.val := by
  induction h with
  | initial => exact .inl rfl
  | @next written s prior appended known out _ eq _ step ih =>
    have here : Rooted entries.val (written ++ [s]) appended.val := eq ▸ ih.next
    rcases step_effect step with same | ⟨x, mx, effect⟩
    · rw [same]; exact here
    cases x with
    | Resolved n t v =>
      have path := effect.path
      split at path
      · exact .inr ⟨n, t, v, mx, path.1 ▸ List.prefix_rfl⟩
      · rw [path.1]; exact here
    | Missing n => rw [effect.segments]; exact here
end

private theorem gap_some {prior out : Vec Std.Usize} {known : Vec Str} (h : Gap prior known out) : out.val ≠ [] := fun e => by
  unfold Gap at h; rw [e] at h; simp at h

private theorem lookup_cons {α : Type} {P : α → Prop} {x : α} {xs o} : Scan.Lookup P (x :: xs) o ↔ (P x ∧ o = some x) ∨ (¬ P x ∧ Scan.Lookup P xs o) := by
  cases o with
  | none => simp [Scan.Lookup]
  | some y => simp only [Scan.Lookup, Scan.First.cons, Option.some.injEq]; exact ⟨fun h => h.imp_left .symm, fun h => h.imp_left .symm⟩

private theorem lookup_congr {α : Type} {P Q : α → Prop} {xs o} (h : ∀ x ∈ xs, (P x ↔ Q x)) (look : Scan.Lookup P xs o) : Scan.Lookup Q xs o := by
  induction xs generalizing o with
  | nil => cases o with
    | none => intro x mx; cases mx
    | some _ => cases Scan.First.mem look
  | cons x xs ih =>
    have here := h x List.mem_cons_self
    exact lookup_cons.mpr ((lookup_cons.mp look).imp (.imp_left here.mp) (.imp (mt here.mpr) (ih fun y my => h y (List.mem_cons_of_mem _ my))))

/-- Lists that agree on what each entry is a key for are searched alike. -/
private theorem lookup_across {α : Type} {R : α → α → Prop} {P : α → Prop} {xs ys x y} (h : List.Forall₂ R xs ys) (same : ∀ {x y}, R x y → (P x ↔ P y))
    (one : Scan.Lookup P xs x) (two : Scan.Lookup P ys y) : Option.Rel R x y := by
  induction h with
  | nil => cases x with
    | none => cases y with
      | none => exact .none
      | some _ => cases Scan.First.mem two
    | some _ => cases Scan.First.mem one
  | cons r _ ih =>
    rcases lookup_cons.mp one with ⟨hit, rfl⟩ | ⟨no, one⟩ <;> rcases lookup_cons.mp two with ⟨hit', rfl⟩ | ⟨no', two⟩
    · exact .some r
    · exact (no' ((same r).mp hit)).elim
    · exact (no ((same r).mpr hit')).elim
    · exact ih one two

/-- **A host that lists a hidden alias as missing says of every name what one that lists the alias says, but for where it leads.** -/
theorem swapped_unshown {unknown hidden : Slice alias.Alias} (swap : Swapped unknown.val hidden.val) (own : AsWritten hidden.val) (s : Str) : Unshown unknown hidden s := by
  have spelled {x y} (r : x = y ∧ (∀ n t v, x = alias.Alias.Resolved n t v → PlanNames.Visible v = true) ∨ ∃ n t v, x = .Missing n ∧ y = .Resolved n t v ∧ PlanNames.Visible v = false) :
      Alias.Spelling x = Alias.Spelling y := by rcases r with ⟨rfl, _⟩ | ⟨_, _, _, rfl, rfl, _⟩ <;> rfl
  have across {x} (m : x ∈ unknown.val) : ∃ y ∈ hidden.val, Alias.Spelling x = Alias.Spelling y ∧ ∀ n t v, x = .Resolved n t v → y = x := by
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m
    have lt' : i < hidden.val.length := by rw [← swap.length_eq]; exact lt
    have r := PlanPairs.each_at swap (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem lt')
    refine ⟨_, List.getElem_mem lt', spelled r, fun n t v e => ?_⟩
    rcases r with ⟨same, _⟩ | ⟨_, _, _, bad, _⟩
    · exact same.symm
    · cases bad.symm.trans e
  have own' : AsWritten unknown.val := fun x mx n t v mt => by
    obtain ⟨y, my, same, _⟩ := across mx
    obtain ⟨y', my', _, keep⟩ := across mt
    rw [same]; exact own y my n t v (keep n t v rfl ▸ my')
  suffices go : ∀ {parts r r'}, Resolved (.Verified unknown) parts r → Resolved (.Verified hidden) parts r' →
      r'.known = r.known ∧ r'.open = r.open ∧ (r.open.val = [] → r' = r) ∧ (r.open.val ≠ [] → r.missing.val ≠ []) by
    intro parts _ _ r r' res res'
    obtain ⟨known, open_, same, gone⟩ := go res res'
    split <;> rename_i shut
    · exact same shut
    · exact ⟨known, open_, gone shut⟩
  intro parts r r' res
  induction res generalizing r' with
  | initial =>
    intro res'
    rw [PlanNames.resolved_empty res']
    exact ⟨rfl, rfl, fun _ => rfl, fun no => (no rfl).elim⟩
  | @next written s prior appended known out before eq eq' step ih =>
    intro res'
    obtain ⟨prior', appended', known', before', eqs, eqk, step'⟩ := PlanNames.resolved_more res'
    obtain ⟨sameKnown, sameOpen, same, gone⟩ := ih before'
    have rooted : Rooted unknown.val (written ++ [s]) appended.val := eq ▸ (resolved_rooted before).next
    have rooted' : Rooted hidden.val (written ++ [s]) appended'.val := eqs ▸ (resolved_rooted before').next
    cases show known' = known from Slice.val_inj (by rw [eqk, eq', sameKnown])
    have whole : prior.open.val = [] → prior' = prior ∧ appended' = appended := fun shut => by
      have e := same shut
      exact ⟨e, Slice.val_inj (by rw [eqs, eq, e])⟩
    unfold PlanNames.Step at step step'
    obtain ⟨x, first, effect⟩ := step
    obtain ⟨y, first', effect'⟩ := step'
    -- The two lists are asked for one spelling, and answer from the same place.
    have both : Option.Rel (fun x y => x = y ∧ (∀ n t v, x = alias.Alias.Resolved n t v → PlanNames.Visible v = true) ∨
        ∃ n t v, x = .Missing n ∧ y = .Resolved n t v ∧ PlanNames.Visible v = false) x y := by
      have one : Scan.Lookup (fun a => (Alias.Spelling a).segments.val = written ++ [s]) unknown.val x := lookup_congr (fun a m => rooted.matches own' m) first
      have two : Scan.Lookup (fun a => (Alias.Spelling a).segments.val = written ++ [s]) hidden.val y := lookup_congr (fun a m => rooted'.matches own m) first'
      exact lookup_across swap (fun r => by rw [spelled r]) one two
    cases both with
    | none =>
      rw [show out = _ from effect, show r' = _ from effect']
      refine ⟨rfl, sameOpen, fun shut => ?_, gone⟩
      obtain ⟨a, b⟩ := whole shut
      rw [a, b]
    | some r =>
      -- A prefix that stays as written keeps the known name and records the same gap.
      have shut (stay : out.known = known ∧ Gap prior.open known out.open) (stay' : r'.known = known ∧ Gap prior'.open known r'.open) (lost : out.missing.val ≠ []) :
          r'.known = out.known ∧ r'.open = out.open ∧ (out.open.val = [] → r' = out) ∧ (out.open.val ≠ [] → out.missing.val ≠ []) := by
        rw [sameOpen] at stay'
        exact ⟨stay'.1.trans stay.1.symm, PlanNames.Gap.unique stay'.2 stay.2, fun e => (gap_some stay.2 e).elim, fun _ => lost⟩
      have misses (m : PlanNames.Misses {prior with segments := appended, known} out) : out.missing.val ≠ [] := by
        have := m.missing
        split at this
        · exact gap_some this
        · rename_i some_; rw [this]; exact some_
      rcases r with ⟨rfl, seen⟩ | ⟨n, t, v, rfl, rfl, dark⟩
      · rename_i x
        cases x with
        | Missing n => exact shut ⟨effect.known, effect.gap⟩ ⟨effect'.known, effect'.gap⟩ (misses effect)
        | Resolved n t v =>
          by_cases open_ : prior.open.val = []
          · obtain ⟨rfl, rfl⟩ := whole open_
            cases PlanNames.VerifiedEffect.unique effect' effect
            have stays := effect.shows_
            unfold PlanNames.Shows at stays
            dsimp only at stays
            rw [ite_eq_left ⟨seen n t v rfl, open_⟩] at stays
            exact ⟨rfl, rfl, fun _ => rfl, fun no => (no (stays.2 ▸ open_)).elim⟩
          · have stay := effect.shows_
            have stay' := effect'.shows_
            unfold PlanNames.Shows at stay stay'
            dsimp only at stay stay'
            rw [ite_eq_right fun h => open_ h.2] at stay
            rw [ite_eq_right fun h => open_ (sameOpen ▸ h.2)] at stay'
            exact shut stay stay' (by rw [show out.missing = prior.missing from effect.missing]; exact gone open_)
      · have stay' := effect'.shows_
        unfold PlanNames.Shows at stay'
        dsimp only at stay'
        rw [ite_eq_right fun h => Bool.false_ne_true (dark.symm.trans h.1)] at stay'
        exact shut ⟨effect.known, effect.gap⟩ stay' (misses effect)

#print axioms veil_views
end AuthzProof.AliasViews
