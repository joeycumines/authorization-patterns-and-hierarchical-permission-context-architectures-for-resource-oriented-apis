module
public import AuthzProof.AdviceRoot
public import AuthzProof.AdviceEnforced
public import AuthzProof.NameOrder

/-! §§1.1, 4.4. The keys proved at a name, exactly; and **whatever a listing
    shows, the server's own rules grant**: a method listed for a scope is one
    the server lets through at every name of that scope. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.Advice
open Triple Grants Hierarchy ClientExpand Gives AdviceOffer NameOrder
open SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter core.slice.iter

/-! ## Keys at a name -/

/-- The key is proved at the name: throughout everything under a resource, somewhere for the service root. -/
def KeyProved (h : List client.Frame) (now : freshness.Timestamp) (maximum : context.Profile) (target : name.Name) (e : descriptor.Key) : Prop :=
  (target.segments.val = [] ∧ ∃ r, Proved h e.permission.key e.patterns.val now maximum r) ∨
    (target.segments.val ≠ [] ∧ ReachKey e target ∧ ∃ t, Holds h e.permission.key e.patterns.val target (.Scope target e.patterns) now maximum t)

/-- The keys proved, each once, in the order of their UTF-16 spelling. -/
def KeyList (cat : descriptor.Catalog) (h : List client.Frame) (now : freshness.Timestamp) (maximum : context.Profile) (target : name.Name) (out : List Str) : Prop :=
  out.Pairwise (Lt text) ∧ ∀ k, k ∈ out ↔ ∃ e ∈ cat.keys.val, KeyProved h now maximum target e ∧ e.permission.key = k

/-- The filter that asks which snapshot speaks about the name. -/
def At (target : name.Name) : client.AnchorFilter := if target.segments.val = [] then .Any else .Target (.Concrete target)

/-- One of the snapshot's newest contexts near the name came in a reply still live. -/
def Current (h : List client.Frame) (now : freshness.Timestamp) (maximum : context.Profile) (f : client.AnchorFilter) (t : Std.Usize) : Prop :=
  ∃ q fr, Newest h t f q ∧ h[q.1]? = some fr ∧ Live now maximum fr

/-- §4.4: no answer where the name is no resource, no snapshot speaks, or nothing live is left to say no with. -/
def Keys (cat : descriptor.Catalog) (h : List client.Frame) (now : freshness.Timestamp) (maximum : context.Profile) (target : name.Name) (out : Option (Vec Str)) : Prop :=
  Pick (target.segments.val ≠ [] ∧ ¬ IsResource cat target) (· = none) (fun out => ∃ w, Winner h (At target) w ∧
    match w with
    | none => out = none
    | some t => ∃ ks : Vec Str, KeyList cat h now maximum target ks.val ∧
        Pick (ks.val = [] ∧ ¬ Current h now maximum (At target) t) (· = none) (· = some ks) out) out

theorem has_live {h : Slice client.Frame} (now : freshness.Timestamp) (maximum : context.Profile) {t f} {latest : Slice (Std.Usize × Std.Usize)}
    (found : ∀ a b : Std.Usize, (a, b) ∈ latest.val ↔ Newest h.val t f (a.val, b.val)) :
    Tests (client.has_live h latest now maximum) (Current h.val now maximum f t) := by
  have look : ∀ a b : Std.Usize, (a, b) ∈ latest.val → ∃ fr, h.val[a.val]? = some fr ∧ Slice.index_usize h a = .ok fr := fun a b m => by
    obtain ⟨_, ⟨fr, _, e, _⟩, _⟩ := (found a b).mp m
    obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.mp e
    exact ⟨_, e, Slice.index_usize_of_lt h a l⟩
  suffices walk : ∀ xs : List (Std.Usize × Std.Usize), (∀ q ∈ xs, q ∈ latest.val) →
      Tests (loop (client.has_live_loop.body h now maximum) ⟨xs⟩) (∃ q ∈ xs, ∃ fr, h.val[q.1.val]? = some fr ∧ Live now maximum fr) by
    unfold client.has_live client.has_live_loop
    simp only [into_iter_eq_ok, bind_ok]
    refine (walk latest.val fun _ m => m).same ⟨?_, ?_⟩
    · rintro ⟨⟨a, b⟩, m, fr, e, live⟩; exact ⟨(a.val, b.val), fr, (found a b).mp m, e, live⟩
    · rintro ⟨⟨a, b⟩, fr, new, e, live⟩
      obtain ⟨_, ⟨fr', _, e', c', _⟩, _⟩ := id new
      have la := (List.getElem?_eq_some_iff.mp e').1; have lb := (List.getElem?_eq_some_iff.mp c').1
      have ba := h.bound; have bb := fr'.contexts.bound
      dsimp only at la lb
      exact ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), (found _ _).mpr new, fr, e, live⟩
  intro xs
  induction xs with
  | nil => intro _; exact ⟨false, rfl, no (by simp)⟩
  | cons q xs ih =>
    intro sub
    obtain ⟨a, b⟩ := q
    obtain ⟨fr, e, at_⟩ := look a b (sub _ List.mem_cons_self)
    obtain ⟨x, run, law⟩ := frame_live fr now maximum
    change Tests (iterate (client.has_live_loop.body h now maximum) (xs.length + 1 + 1) ⟨(a, b) :: xs⟩) _
    have turn : client.has_live_loop.body h now maximum ⟨(a, b) :: xs⟩ = .ok (if x then .done true else .cont ⟨xs⟩) := by
      simp only [client.has_live_loop.body, IteratorSliceIter.next_cons, bind_ok, at_, run]; cases x <;> rfl
    cases x with
    | true =>
      rw [SchemaRules.iterate_done turn]
      exact ⟨true, rfl, yes ⟨_, List.mem_cons_self, fr, e, law.mp rfl⟩⟩
    | false =>
      rw [SchemaRules.iterate_step turn]
      refine (ih fun q m => sub q (List.mem_cons_of_mem _ m)).same ⟨fun ⟨q, m, h⟩ => ⟨q, List.mem_cons_of_mem _ m, h⟩, ?_⟩
      rintro ⟨q, m, fr', e', live⟩
      rcases List.mem_cons.mp m with rfl | m
      · cases e.symm.trans e'; exact Bool.noConfusion (law.mpr live)
      · exact ⟨q, m, fr', e', live⟩

theorem key_step (s : client.Advice) (clean : Clean s.history.val) (target : name.Name) (ct : Canonical target) (e : descriptor.Key) :
    ∃ b, (∀ rest out, client.Advice.allowed_keys_loop0.body s.catalog s.history s.now s.maximum target ⟨e :: rest⟩ out =
        (if b then context.insert_sorted_text out e.permission.key >>= fun w => .ok (.cont (⟨rest⟩, w)) else .ok (.cont (⟨rest⟩, out)))) ∧
      (b = true ↔ KeyProved s.history.val s.now s.maximum target e) := by
  unfold KeyProved
  by_cases root : target.segments.val = []
  · obtain ⟨rs, run, law⟩ := key_regions s clean e.permission.key e.patterns s.now
    have empty : ∃ b, alloc.vec.Vec.is_empty rs = .ok (!b) ∧ (b = true ↔ ∃ r, Proved s.history.val e.permission.key e.patterns.val s.now s.maximum r) := by
      cases eq : rs.val with
      | nil => exact ⟨false, by simp [alloc.vec.Vec.is_empty, eq], no fun ⟨r, h⟩ => by have := (law.are r).mpr h; rw [eq] at this; cases this⟩
      | cons r rest => exact ⟨true, by simp [alloc.vec.Vec.is_empty, eq], yes ⟨r, (law.are r).mp (by rw [eq]; simp)⟩⟩
    obtain ⟨b, em, is⟩ := empty
    refine ⟨b, fun rest out => ?_, is.trans (by simp [root])⟩
    simp only [client.Advice.allowed_keys_loop0.body, IteratorSliceIter.next_cons, nameIsRoot, bind_ok, root, decide_true, ↓reduceIte, Vec.deref_eq, run, em]
    cases b <;> rfl
  · obtain ⟨x, rx, lx⟩ := Hierarchy.key_reaches e target
    obtain ⟨o, run, law⟩ := scope_slot s clean e.permission.key target ct e.patterns s.now
    refine ⟨x && o.isSome, fun rest out => ?_, ?_⟩
    · simp only [client.Advice.allowed_keys_loop0.body, IteratorSliceIter.next_cons, nameIsRoot, bind_ok, root, decide_false, Bool.false_eq_true, ↓reduceIte, rx, Vec.deref_eq,
        client.Advice.scope_allowed, run]
      cases x <;> cases o <;> rfl
    · rw [Bool.and_eq_true, lx, Option.isSome_iff_exists]
      simp only [root, false_and, ne_eq, not_false_eq_true, true_and, false_or]
      exact and_congr_right fun _ => exists_congr law

/-- The translation writes the same loop once per branch. -/
theorem keys_twice (it : Iter descriptor.Key) (c h t p n) (out : Vec Str) :
    client.Advice.allowed_keys_loop1 it c h t p n out = client.Advice.allowed_keys_loop0 it c h t p n out := by
  have same : client.Advice.allowed_keys_loop1.body = client.Advice.allowed_keys_loop0.body := by
    funext c h t p n it out
    unfold client.Advice.allowed_keys_loop1.body client.Advice.allowed_keys_loop0.body
    rfl
  unfold client.Advice.allowed_keys_loop1 client.Advice.allowed_keys_loop0
  rw [same]

theorem key_list (s : client.Advice) (clean : Clean s.history.val) (target : name.Name) (ct : Canonical target) (room : s.catalog.keys.val.length + 1 < UScalarTy.Usize.size) :
    ∃ out, client.Advice.allowed_keys_loop0 ⟨s.catalog.keys.val⟩ s.catalog s.history s.now s.maximum target (Vec.new _) = .ok out ∧
      KeyList s.catalog s.history.val s.now s.maximum target out.val := by
  let P := KeyProved s.history.val s.now s.maximum target
  unfold client.Advice.allowed_keys_loop0
  refine total (loop_total (body := fun x : Iter descriptor.Key × Vec Str => client.Advice.allowed_keys_loop0.body s.catalog s.history s.now s.maximum target x.1 x.2)
    (fun x => ∃ seen, s.catalog.keys.val = seen ++ x.1.remaining ∧ x.2.val.Pairwise (Lt text) ∧ x.2.val.length ≤ seen.length ∧
      ∀ k, k ∈ x.2.val ↔ ∃ e ∈ seen, P e ∧ e.permission.key = k) (fun x => x.1.remaining.length)
    (fun out => KeyList s.catalog s.history.val s.now s.maximum target out.val) ?_ (⟨s.catalog.keys.val⟩, Vec.new _) ⟨[], by simp, by simp [Vec.new], by simp [Vec.new], by simp [Vec.new]⟩
    (by change s.catalog.keys.val.length < s.catalog.keys.val.length + 1; omega)) trivial
  rintro ⟨⟨rest⟩, out⟩ ⟨seen, split, order, size, are⟩
  dsimp only at split order size are
  refine total_iff.mpr fun _ => ?_
  cases rest with
  | nil => refine ⟨.done out, rfl, order, fun k => ?_⟩; rw [split, List.append_nil]; exact are k
  | cons e rest =>
    have short : seen.length + 1 ≤ s.catalog.keys.val.length := by rw [split]; simp
    obtain ⟨b, step, law⟩ := key_step s clean target ct e
    dsimp only
    rw [step]
    cases b with
    | true =>
      obtain ⟨w, put, sorted, mem, grow⟩ := insert_text out e.permission.key order (by omega)
      refine ⟨.cont (⟨rest⟩, w), by simp only [↓reduceIte, put, bind_ok], ⟨seen ++ [e], by simp [split], sorted, by simp; omega, fun k => ?_⟩, by simp⟩
      dsimp only
      rw [mem, are]
      constructor
      · rintro (⟨x, m, h⟩ | rfl)
        · exact ⟨x, List.mem_append_left _ m, h⟩
        · exact ⟨e, by simp, law.mp rfl, rfl⟩
      · rintro ⟨x, m, h⟩
        rcases List.mem_append.mp m with m | m
        · exact .inl ⟨x, m, h⟩
        · cases List.mem_singleton.mp m; exact .inr h.2.symm
    | false =>
      refine ⟨.cont (⟨rest⟩, out), rfl, ⟨seen ++ [e], by simp [split], order, by simp; omega, fun k => ?_⟩, by simp⟩
      dsimp only
      rw [are]
      constructor
      · rintro ⟨x, m, h⟩; exact ⟨x, List.mem_append_left _ m, h⟩
      · rintro ⟨x, m, h⟩
        rcases List.mem_append.mp m with m | m
        · exact ⟨x, m, h⟩
        · cases List.mem_singleton.mp m; exact Bool.noConfusion (law.mpr h.1)

/-- **The keys proved at a name are exact.** -/
theorem allowed_keys (s : client.Advice) (clean : Clean s.history.val) (target : name.Name) (ct : Canonical target) (room : s.catalog.keys.val.length + 1 < UScalarTy.Usize.size) :
    ∃ out, client.Advice.allowed_keys s target = .ok out ∧ Keys s.catalog s.history.val s.now s.maximum target out := by
  obtain ⟨w, win, won⟩ := winning_slot s (At target) clean.replies
  obtain ⟨ks, list, exact_⟩ := key_list s clean target ct room
  obtain ⟨r, res, isRes⟩ := catalog_is_resource s.catalog target
  have finish : ∃ out, (match w with
      | none => Result.ok none
      | some token => do
        let latest ← client.latest_contexts s.history token (At target)
        let b1 ← alloc.vec.Vec.is_empty ks
        if b1 then do
          let b2 ← client.has_live s.history (Vec.deref latest) s.now s.maximum
          if b2 then .ok (some ks) else .ok none
        else .ok (some ks)) = .ok out ∧ (match w with
          | none => out = none
          | some t => ∃ ks : Vec Str, KeyList s.catalog s.history.val s.now s.maximum target ks.val ∧
              Pick (ks.val = [] ∧ ¬ Current s.history.val s.now s.maximum (At target) t) (· = none) (· = some ks) out) := by
    cases w with
    | none => exact ⟨none, rfl, rfl⟩
    | some t =>
      obtain ⟨latest, newest, _, found⟩ := latest_contexts s.history t (At target) clean.replies (by have := clean.many; omega)
      obtain ⟨b, live, law⟩ := has_live s.now s.maximum found
      dsimp only
      simp only [newest, bind_ok, Vec.deref_eq, live]
      cases e : ks.val with
      | nil =>
        have em : alloc.vec.Vec.is_empty ks = .ok true := by simp [alloc.vec.Vec.is_empty, e]
        simp only [em, bind_ok, ↓reduceIte]
        cases b with
        | true => exact ⟨some ks, rfl, ks, exact_, .inr ⟨fun h => h.2 (law.mp rfl), rfl⟩⟩
        | false => exact ⟨none, rfl, ks, exact_, .inl ⟨⟨e, fun h => Bool.noConfusion (law.mpr h)⟩, rfl⟩⟩
      | cons k rest =>
        have em : alloc.vec.Vec.is_empty ks = .ok false := by simp [alloc.vec.Vec.is_empty, e]
        exact ⟨some ks, by simp only [em, bind_ok, Bool.false_eq_true, ↓reduceIte], ks, exact_, .inr ⟨fun h => (by rw [e] at h; cases h.1), rfl⟩⟩
  obtain ⟨out, go, told⟩ := finish
  unfold client.Advice.allowed_keys Keys
  rw [nameIsRoot, bind_ok]
  by_cases root : target.segments.val = []
  · have f : At target = .Any := ite_eq_left root
    rw [f] at win go
    refine ⟨out, ?_, .inr ⟨fun h => h.1 root, w, won, told⟩⟩
    simp only [root, decide_true, ↓reduceIte, bind_ok, win, descriptor.Catalog.impl.keys, Vec.deref_eq, into_iter_eq_ok, list]
    exact go
  · have f : At target = .Target (.Concrete target) := ite_eq_right root
    rw [f] at win go
    simp only [root, decide_false, Bool.false_eq_true, ↓reduceIte, res, bind_ok]
    cases r with
    | false => exact ⟨none, rfl, .inl ⟨⟨root, fun h => Bool.noConfusion (isRes.mpr h)⟩, rfl⟩⟩
    | true =>
      refine ⟨out, ?_, .inr ⟨fun h => h.2 (isRes.mp rfl), w, won, told⟩⟩
      simp only [↓reduceIte, nameClone, bind_ok, win, descriptor.Catalog.impl.keys, Vec.deref_eq, into_iter_eq_ok, keys_twice, list]
      exact go

#print axioms allowed_keys
end AuthzProof.Advice
