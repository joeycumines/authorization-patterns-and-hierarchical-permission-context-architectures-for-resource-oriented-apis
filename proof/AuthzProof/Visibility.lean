module
public import AuthzProof.OptionRules

/-! Marking the files that can use a declaration marks exactly the files that see it (§4.2).

One pass in import order finds the files that pass a declaration on, and a second the files that import one of those. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter (Iter)
open descriptor.schema (File)
open AuthzProof.ImportOrder (row places over counted next_of_lt)

namespace AuthzProof.SchemaRules
open Gives

theorem index_known {α : Type} {v : Vec α} {i : Std.Usize} {x} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp h
  rw [alloc.vec.Vec.index_usize_eq,alloc.vec.Vec.deref_eq,Slice.index_usize_of_lt _ _ lt,e]

/-! ## Looking for a mark -/

theorem any_loop {α : Type} {body : Iter α → Result (ControlFlow (Iter α) Bool)} {q : α → Prop} (last : body ⟨[]⟩ = .ok (.done false)) :
    ∀ xs : List α, (∀ x ∈ xs, ∀ ys, ∃ b : Bool, body ⟨x :: ys⟩ = .ok (if b then .done true else .cont ⟨ys⟩) ∧ (b = true ↔ q x)) →
      ∃ b, loop body ⟨xs⟩ = .ok b ∧ (b = true ↔ ∃ x ∈ xs, q x) := by
  intro xs turn
  change ∃ b, iterate body (xs.length + 1) ⟨xs⟩ = .ok b ∧ _
  induction xs with
  | nil => exact ⟨false, by simp [iterate, last], by simp⟩
  | cons x xs ih =>
    obtain ⟨b, e, is⟩ := turn x (by simp) xs
    rw [List.length_cons, iterate, e]
    cases b with
    | true => exact ⟨true, rfl, by simp [is.mp rfl]⟩
    | false =>
      obtain ⟨b, run, all⟩ := ih fun y m => turn y (by simp [m])
      have not : ¬ q x := fun h => Bool.false_ne_true (is.mpr h)
      exact ⟨b, run, by simp [all, not]⟩

/-- This position is marked. -/
def Flagged (v : List Bool) (i : Nat) : Prop := v[i]? = some true

theorem marked_known (files : Slice Std.Usize) (marks : Slice Bool) (inside : ∀ x ∈ files.val, x.val < marks.val.length) :
    ∃ b, descriptor.schema.imports.marked files marks = .ok b ∧ (b = true ↔ ∃ x ∈ files.val, Flagged marks.val x.val) := by
  refine any_loop (body := descriptor.schema.imports.marked_loop.body marks) rfl files.val fun x m ys => ⟨marks.val[x.val]'(inside x m), ?_, ?_⟩
  · refine on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, Slice.index_usize_of_lt _ _ (inside x m), ?_⟩⟩
    cases marks.val[x.val]'(inside x m) <;> rfl
  · simp [Flagged, List.getElem?_eq_getElem (inside x m)]

theorem picked_known (imports positions : Slice Std.Usize) (marks : Slice Bool) (within : ∀ p ∈ positions.val, p.val < imports.val.length)
    (inside : ∀ x ∈ imports.val, x.val < marks.val.length) :
    ∃ b, descriptor.schema.imports.picked imports positions marks = .ok b ∧
      (b = true ↔ ∃ p ∈ positions.val, ∃ x, imports.val[p.val]? = some x ∧ Flagged marks.val x.val) := by
  refine any_loop (body := descriptor.schema.imports.picked_loop.body imports marks) rfl positions.val fun p m ys => ?_
  have lt := within p m
  have lt' := inside _ (List.getElem_mem lt)
  refine ⟨marks.val[(imports.val[p.val]).val], ?_, ?_⟩
  · refine on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, Slice.index_usize_of_lt _ _ lt, on_ok.mpr ⟨_, Slice.index_usize_of_lt _ _ lt', ?_⟩⟩⟩
    cases marks.val[(imports.val[p.val]).val] <;> rfl
  · simp [Flagged, List.getElem?_eq_getElem lt, List.getElem?_eq_getElem lt']

/-! ## Passing a declaration on -/

/-- A file that declares, or publicly imports a file that passes the declaration on. -/
inductive Carries (files : List File) (imports : Nat → List Nat) (declared : Nat → Prop) : Nat → Prop
  | own {i} : declared i → Carries files imports declared i
  | on {i f p j} : files[i]? = some f → p ∈ f.public_dependencies.val → (imports i)[p.val]? = some j → Carries files imports declared j →
      Carries files imports declared i

/-- Some file of this name is one of these. -/
def OneOf (files : List File) (P : Nat → Prop) (n : Str) : Prop := ∃ j g, files[j]? = some g ∧ g.name = n ∧ P j

section
variable {files : List File} {rows : List (Vec Std.Usize)} {declared : Nat → Prop}

theorem Point.lt {is ns} (h : Point files is ns) : ∀ i ∈ is, i.val < files.length := fun i m => by
  obtain ⟨n, _, e⟩ := h.name m
  obtain ⟨g, at_, _⟩ := Option.map_eq_some_iff.mp e
  exact (List.getElem?_eq_some_iff.mp at_).1

theorem Point.any (nd : (files.map (·.name)).Nodup) {is ns} (h : Point files is ns) (P : Nat → Prop) :
    (∃ i ∈ is, P i.val) ↔ ∃ n ∈ ns, OneOf files P n := by
  constructor
  · rintro ⟨i, m, p⟩
    obtain ⟨n, m, e⟩ := h.name m
    obtain ⟨g, at_, e⟩ := Option.map_eq_some_iff.mp e
    exact ⟨n, m, i.val, g, at_, e, p⟩
  · rintro ⟨n, m, j, g, at_, e, p⟩
    obtain ⟨i, m, e'⟩ := h.place m
    obtain ⟨g', at', e'⟩ := Option.map_eq_some_iff.mp e'
    exact ⟨i, m, same_place nd at_ at' (e.trans e'.symm) ▸ p⟩

theorem Rows.nth (h : Rows files files rows) {i : Nat} {f} (here : files[i]? = some f) {p : Nat} {j} (at_ : (row rows i)[p]? = some j) :
    ∃ g, files[j]? = some g ∧ (imported f)[p]? = some g.name := by
  obtain ⟨v, _, pts, e⟩ := h.at_ here
  rw [e, List.getElem?_map] at at_
  obtain ⟨k, at', rfl⟩ := Option.map_eq_some_iff.mp at_
  have := congrArg (·[p]?) pts
  simp only [List.getElem?_map, at', Option.map_some, nameAt] at this
  obtain ⟨n, en, e⟩ := Option.map_eq_some_iff.mp this.symm
  obtain ⟨g, eg, rfl⟩ := Option.map_eq_some_iff.mp e.symm
  exact ⟨g, eg, en⟩

theorem Rows.nth_name (h : Rows files files rows) {i : Nat} {f} (here : files[i]? = some f) {p : Nat} {n} (at_ : (imported f)[p]? = some n) :
    ∃ j g, (row rows i)[p]? = some j ∧ files[j]? = some g ∧ g.name = n := by
  obtain ⟨v, _, pts, e⟩ := h.at_ here
  have := congrArg (·[p]?) pts
  simp only [List.getElem?_map, at_, Option.map_some] at this
  obtain ⟨k, ek, e'⟩ := Option.map_eq_some_iff.mp this
  obtain ⟨g, eg, e'⟩ := Option.map_eq_some_iff.mp e'
  exact ⟨k.val, g, by rw [e, List.getElem?_map, ek]; rfl, eg, e'⟩

/-- A public import is one of the ordinary imports. -/
theorem public_name {f : File} (sound : Sound f) {p : Std.Usize} (m : p ∈ f.public_dependencies.val) :
    (imported f)[p.val]? = f.dependencies.val[p.val]? := List.getElem?_append_left (sound.1 p m)

/-- What a file imports, with or without what it imports only for options. -/
def brought (options : Bool) (f : File) : List Str := f.dependencies.val ++ if options then f.option_dependencies.val else []

theorem brought_sees {options : Bool} {f : File} {n} (m : n ∈ brought options f) : Sees files f options n := by
  rcases List.mem_append.mp m with m | m
  · exact .direct m
  · cases options with
    | true => exact .option rfl m
    | false => cases m

/-- A file that passes a declaration on is seen with the file that declares. -/
theorem supplies_seen (rs : Rows files files rows) (sound : ∀ f ∈ files, Sound f) {options f' i} (s : Carries files (row rows) declared i) :
    ∀ f, files[i]? = some f → Sees files f' options f.name → ∃ n, OneOf files declared n ∧ Sees files f' options n := by
  induction s with
  | own d => exact fun f here h => ⟨_, ⟨_, f, here, rfl, d⟩, h⟩
  | on here m at_ _ ih =>
    intro f here' h
    cases here.symm.trans here'
    obtain ⟨g, eg, en⟩ := rs.nth here at_
    have mem := List.mem_of_getElem? here
    rw [public_name (sound _ mem) m] at en
    exact ih g eg (.onward h mem m en)

theorem seen_supplies (rs : Rows files files rows) (nd : (files.map (·.name)).Nodup) (sound : ∀ f ∈ files, Sound f) {options f n}
    (h : Sees files f options n) : OneOf files (Carries files (row rows) declared) n →
      ∃ n ∈ brought options f, OneOf files (Carries files (row rows) declared) n := by
  induction h with
  | direct m => exact fun h => ⟨_, List.mem_append_left _ m, h⟩
  | option ok m => exact fun h => ⟨_, List.mem_append_right _ (by simpa [ok] using m), h⟩
  | @onward g p n _ hg m en ih =>
    rintro ⟨j, x, ex, rfl, s⟩
    obtain ⟨i, here⟩ := List.getElem?_of_mem hg
    obtain ⟨j', y, at_, ey, e⟩ := rs.nth_name here (n := x.name) (by rw [public_name (sound _ hg) m]; exact en)
    cases same_place nd ey ex e
    exact ih ⟨i, g, here, rfl, .on here m at_ s⟩

/-- A file uses a declaration if it passes it on or imports a file that does, which is when it sees a file that declares. -/
theorem uses (rs : Rows files files rows) (nd : (files.map (·.name)).Nodup) (sound : ∀ f ∈ files, Sound f) (options : Bool) {i : Nat} {f}
    (here : files[i]? = some f) :
    (Carries files (row rows) declared i ∨ ∃ n ∈ brought options f, OneOf files (Carries files (row rows) declared) n) ↔
      ∃ n, OneOf files declared n ∧ Visible files f options n := by
  have mem := List.mem_of_getElem? here
  constructor
  · rintro (s | ⟨n, m, j, g, eg, rfl, s⟩)
    · cases s with
      | own d => exact ⟨_, ⟨i, f, here, rfl, d⟩, .inl rfl⟩
      | on here' m at_ s =>
        cases here.symm.trans here'
        obtain ⟨g, eg, en⟩ := rs.nth here at_
        rw [public_name (sound _ mem) m] at en
        obtain ⟨n, d, h⟩ := supplies_seen rs sound s g eg (.direct (options := options) (List.mem_of_getElem? en))
        exact ⟨n, d, .inr h⟩
    · obtain ⟨n, d, h⟩ := supplies_seen rs sound s g eg (brought_sees m)
      exact ⟨n, d, .inr h⟩
  · rintro ⟨n, ⟨j, g, eg, rfl, d⟩, e | h⟩
    · exact .inl (.own (same_place nd eg here e ▸ d))
    · exact .inr (seen_supplies rs nd sound h ⟨j, g, eg, rfl, .own d⟩)
end

/-! ## The marks themselves -/

section
variable {s : Schema}

theorem mark_set (v : Vec Bool) (i : Std.Usize) (lt : i.val < v.val.length) (j : Nat) :
    Flagged (Slice.set v i true).val j ↔ j = i.val ∨ Flagged v.val j := by
  simp only [Flagged, Slice.set_val, List.getElem?_set]
  by_cases e : i.val = j
  · subst e; simp [lt]
  · simp [e, Ne.symm e]

/-- No file marked, or the one at a position. -/
theorem only_known (s : Schema) (wanted : Option Std.Usize) (inside : ∀ i, wanted = some i → i.val < s.files.val.length) :
    ∃ v, descriptor.schema.imports.Schema.only s wanted = .ok v ∧ v.val.length = s.files.val.length ∧
      ∀ j, Flagged v.val j ↔ ∃ i, wanted = some i ∧ i.val = j := by
  obtain ⟨v, run, len, none⟩ := counted (body := fun x => descriptor.schema.imports.Schema.only_loop.body s x.1 x.2) s.files.val.length s.files.bound
    (fun v i => v.val = List.replicate i false ∧ i ≤ s.files.val.length) (fun v => v.val.length = s.files.val.length ∧ ∀ j, ¬ Flagged v.val j)
    (fun v i ⟨all, le⟩ => ⟨le, by
      by_cases lt : i.val < s.files.val.length
      · obtain ⟨j, add, jv⟩ := next_of_lt lt s.files.bound
        have fits : v.val.length + 1 < UScalarTy.Usize.size := by have := s.files.bound; rw [all, List.length_replicate]; omega
        exact .inr ⟨_, j, (ite_eq_left (ShapeBound.below.mpr lt)).trans
          (on_ok.mpr ⟨_, alloc.vec.Vec.push_of_lt v false fits, on_ok.mpr ⟨_, add, rfl⟩⟩), jv, by
            dsimp only; rw [all, jv, List.replicate_succ'], by omega⟩
      · exact .inl ⟨v, ite_eq_right (mt ShapeBound.below.mp lt), by rw [all, List.length_replicate]; omega, fun j h => by
          rw [Flagged, all] at h; have := List.mem_of_getElem? h; simp at this⟩⟩)
    (alloc.vec.Vec.new Bool) ⟨0, by decide⟩ ⟨rfl, Nat.zero_le _⟩
  cases wanted with
  | none => exact ⟨v, on_ok.mpr ⟨v, run, rfl⟩, len, fun j => by simp [none j]⟩
  | some i =>
    have lt : i.val < v.val.length := len ▸ inside i rfl
    refine ⟨Slice.set v i true, on_ok.mpr ⟨v, run, ?_⟩, by simpa using len, fun j => (mark_set v i lt j).trans (by simp [none j, eq_comm])⟩
    dsimp only
    rw [alloc.vec.Vec.index_mut_usize_eq, Slice.index_mut_usize_of_lt _ _ (by simpa using lt), bind_ok]; rfl

theorem republishes_known (linked : Linked s) {i : Std.Usize} {f} (here : s.files.val[i.val]? = some f) (marks : Slice Bool)
    (size : marks.val.length = s.files.val.length) :
    ∃ b, descriptor.schema.imports.Schema.republishes s i marks = .ok b ∧
      (b = true ↔ ∃ p ∈ f.public_dependencies.val, ∃ j, (row s.links.imports.val i.val)[p.val]? = some j ∧ Flagged marks.val j) := by
  obtain ⟨v, at_, pts, e⟩ := linked.linking.rows.at_ here
  have sound := linked.sound f (List.mem_of_getElem? here)
  have len : v.val.length = (imported f).length := by simpa using congrArg List.length pts
  obtain ⟨b, run, is⟩ := picked_known (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref f.public_dependencies) marks
    (fun p m => by
      have := sound.1 p m
      show p.val < v.val.length
      rw [len, imported, List.length_append]; omega)
    fun x m => size ▸ pts.lt x m
  refine ⟨b, on_ok.mpr ⟨_, index_known here, on_ok.mpr ⟨_, index_known at_, run⟩⟩, is.trans ?_⟩
  refine exists_congr fun p => and_congr_right fun _ => ?_
  rw [e, List.getElem?_map]
  exact ⟨fun ⟨x, at_, m⟩ => ⟨x.val, by rw [show v.val[p.val]? = some x from at_]; rfl, m⟩, fun ⟨j, at_, m⟩ => by
    obtain ⟨x, at', rfl⟩ := Option.map_eq_some_iff.mp at_; exact ⟨x, at', m⟩⟩

theorem imports_known (linked : Linked s) {i : Std.Usize} {f} (here : s.files.val[i.val]? = some f) (options : Bool) :
    ∃ v, descriptor.schema.imports.Schema.imports s i options = .ok v ∧ Point s.files.val v.val (brought options f) := by
  obtain ⟨v, at_, pts, _⟩ := linked.linking.rows.at_ here
  have len : v.val.length = (imported f).length := by simpa using congrArg List.length pts
  cases options with
  | true => exact ⟨_, on_ok.mpr ⟨_, index_known at_, rfl⟩, pts⟩
  | false =>
    obtain ⟨a, b, run, both, size⟩ := split_at_spec (alloc.vec.Vec.deref v) (alloc.vec.Vec.len f.dependencies)
      (by rw [alloc.vec.Vec.len_val]; show _ ≤ v.val.length; rw [len, imported, List.length_append]; omega)
    refine ⟨a, on_ok.mpr ⟨_, index_known at_, (ite_eq_right Bool.false_ne_true).trans
      (on_ok.mpr ⟨_, index_known here, on_ok.mpr ⟨_, run, rfl⟩⟩)⟩, ?_⟩
    have pts : (a.val ++ b.val).map (nameAt s.files.val) = (imported f).map some := by rw [both]; exact pts
    rw [List.map_append, imported, List.map_append] at pts
    rw [alloc.vec.Vec.len_val] at size
    have := (List.append_inj pts (by simpa using size)).1
    simpa [Point, brought] using this

/-- The files that can use what the marked files declare are those that see one of them. -/
theorem users_known (linked : Linked s) (declaring : Vec Bool) (size : declaring.val.length = s.files.val.length) (options : Bool) :
    ∃ v, descriptor.schema.imports.Schema.users s declaring options = .ok v ∧ v.val.length = s.files.val.length ∧
      ∀ (i : Nat) f, s.files.val[i]? = some f →
        (Flagged v.val i ↔ ∃ n, OneOf s.files.val (Flagged declaring.val) n ∧ Visible s.files.val f options n) := by
  have nd := linked.complete.1
  have rs := linked.linking.rows
  let Sup := Carries s.files.val (row s.links.imports.val) (Flagged declaring.val)
  obtain ⟨supplies, run0, len, done, whole, marks⟩ := over
    (body := fun x => descriptor.schema.imports.Schema.users_loop0.body s.extension_package s.tags s.core_client s.files s.messages s.enums s.services
      s.extensions s.file_names s.symbols s.links.imports s.links.order s.annotators x.1 x.2)
    (fun xs v => v.val.length = s.files.val.length ∧ ∃ done, places s.links.order = done ++ xs.map (·.val) ∧
      ∀ j, (j ∈ done → (Flagged v.val j ↔ Sup j)) ∧ (j ∉ done → (Flagged v.val j ↔ Flagged declaring.val j)))
    (fun _ _ => rfl) (fun x xs v ⟨len, done, whole, marks⟩ => by
      rw [List.map_cons] at whole
      have lt : x.val < s.files.val.length := (linked.linking.all _).mp (by rw [whole]; simp)
      have here := List.getElem?_eq_getElem lt
      have new : x.val ∉ done := fun m => by
        have := linked.linking.once; rw [whole, List.nodup_append] at this
        exact this.2.2 _ m _ (by simp) rfl
      have before := linked.linking.order.before whole
      obtain ⟨b, run, is⟩ := republishes_known linked here (alloc.vec.Vec.deref v) len
      have is : b = true ↔ ∃ p ∈ (s.files.val[x.val]).public_dependencies.val, ∃ j, (row s.links.imports.val x.val)[p.val]? = some j ∧ Sup j :=
        is.trans ⟨fun ⟨p, m, j, at_, k⟩ => ⟨p, m, j, at_, ((marks j).1 (before j (List.mem_of_getElem? at_))).mp k⟩,
          fun ⟨p, m, j, at_, k⟩ => ⟨p, m, j, at_, ((marks j).1 (before j (List.mem_of_getElem? at_))).mpr k⟩⟩
      have sup : Sup x.val ↔ Flagged declaring.val x.val ∨ b = true := by
        constructor
        · intro h
          cases h with
          | own d => exact .inl d
          | on here' m at_ k => cases here.symm.trans here'; exact .inr (is.mpr ⟨_, m, _, at_, k⟩)
        · rintro (d | h)
          · exact .own d
          · obtain ⟨p, m, j, at_, k⟩ := is.mp h; exact .on here m at_ k
      have lt' : x.val < v.val.length := len ▸ lt
      refine ⟨if b then Slice.set v x true else v, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨b, run, ?_⟩⟩, by cases b <;> simpa using len,
        done ++ [x.val], by simp [whole], fun j => ?_⟩
      · cases b with
        | false => rfl
        | true =>
          refine (ite_eq_left rfl).trans ?_
          rw [alloc.vec.Vec.index_mut_usize_eq, Slice.index_mut_usize_of_lt _ _ (by simpa using lt'), bind_ok]; rfl
      · have now : Flagged (if b then Slice.set v x true else v : Vec Bool).val j ↔ (b = true ∧ j = x.val) ∨ Flagged v.val j := by
          cases b with
          | false => simp
          | true => exact (mark_set v x lt' j).trans (by simp)
        rw [now]
        constructor
        · intro m
          rcases List.mem_append.mp m with m | m
          · have : j ≠ x.val := fun e => new (e ▸ m)
            simp [this, (marks j).1 m]
          · rw [List.mem_singleton.mp m, sup, (marks _).2 new]; simp [or_comm]
        · intro m
          have : j ≠ x.val ∧ j ∉ done := by simpa [not_or, and_comm] using m
          simp [this.1, (marks j).2 this.2])
    s.links.order.val declaring ⟨size, [], by simp [places], fun j => ⟨by simp, fun _ => Iff.rfl⟩⟩
  have whole : ∀ i < s.files.val.length, i ∈ done := fun i lt => by
    have := (linked.linking.all i).mpr lt; rw [whole] at this; simpa using this
  have all : ∀ j, Flagged supplies.val j ↔ Sup j := fun j => by
    by_cases lt : j < s.files.val.length
    · exact (marks j).1 (whole j lt)
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · exact (lt (len ▸ (List.getElem?_eq_some_iff.mp h).1)).elim
      · refine (lt ?_).elim
        cases h with
        | own d => exact size ▸ (List.getElem?_eq_some_iff.mp d).1
        | on here _ _ _ => exact (List.getElem?_eq_some_iff.mp here).1
  obtain ⟨v, run1, len', marks'⟩ := counted
    (body := fun x => descriptor.schema.imports.Schema.users_loop1.body s.extension_package s.tags s.core_client s.files s.messages s.enums s.services
      s.extensions s.file_names s.symbols s.links.imports s.links.order s.annotators options supplies x.1 x.2) s.files.val.length s.files.bound
    (fun v i => v.val.length = i ∧ i ≤ s.files.val.length ∧ ∀ (j : Nat) f, j < i → s.files.val[j]? = some f →
      (Flagged v.val j ↔ Sup j ∨ ∃ n ∈ brought options f, OneOf s.files.val Sup n))
    (fun v => v.val.length = s.files.val.length ∧ ∀ (j : Nat) f, s.files.val[j]? = some f →
      (Flagged v.val j ↔ Sup j ∨ ∃ n ∈ brought options f, OneOf s.files.val Sup n))
    (fun v i ⟨size, le, before⟩ => ⟨le, by
      by_cases lt : i.val < s.files.val.length
      · have here := List.getElem?_eq_getElem lt
        obtain ⟨j, add, jv⟩ := next_of_lt lt s.files.bound
        have fits : v.val.length + 1 < UScalarTy.Usize.size := by have := s.files.bound; omega
        have lt' : i.val < supplies.val.length := len ▸ lt
        have grown : ∀ b : Bool, (b = true ↔ Sup i.val ∨ ∃ n ∈ brought options s.files.val[i.val], OneOf s.files.val Sup n) →
            let w : Vec Bool := ⟨v.val ++ [b], by simpa using fits⟩
            w.val.length = j.val ∧ j.val ≤ s.files.val.length ∧ ∀ (k : Nat) f, k < j.val → s.files.val[k]? = some f →
              (Flagged w.val k ↔ Sup k ∨ ∃ n ∈ brought options f, OneOf s.files.val Sup n) := by
          intro b is
          refine ⟨by simp [size, jv], by omega, fun k f below hf => ?_⟩
          by_cases e : k = i.val
          · subst e; cases here.symm.trans hf
            refine Iff.trans ?_ is
            simp [Flagged, ← size]
          · refine Iff.trans ?_ (before k f (by omega) hf)
            simp only [Flagged]; rw [List.getElem?_append_left (by omega)]
        have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) supplies i = .ok supplies.val[i.val] := ShapeBound.index_eq _ i lt'
        have sup : supplies.val[i.val] = true ↔ Sup i.val := by rw [← all]; simp [Flagged, List.getElem?_eq_getElem lt']
        by_cases h : supplies.val[i.val] = true
        · exact .inr ⟨_, j, (ite_eq_left (ShapeBound.below.mpr lt)).trans (on_ok.mpr ⟨_, read, (ite_eq_left h).trans
            (on_ok.mpr ⟨_, alloc.vec.Vec.push_of_lt v true fits, on_ok.mpr ⟨_, add, rfl⟩⟩)⟩), jv, grown true (by simp [sup.mp h])⟩
        · obtain ⟨is, eis, pts⟩ := imports_known linked here options
          obtain ⟨b, run, found⟩ := marked_known is (alloc.vec.Vec.deref supplies) fun x m => len ▸ pts.lt x m
          refine .inr ⟨_, j, (ite_eq_left (ShapeBound.below.mpr lt)).trans (on_ok.mpr ⟨_, read, (ite_eq_right h).trans
            (on_ok.mpr ⟨_, eis, on_ok.mpr ⟨_, run, on_ok.mpr ⟨_, alloc.vec.Vec.push_of_lt v b fits, on_ok.mpr ⟨_, add, rfl⟩⟩⟩⟩)⟩), jv, grown b ?_⟩
          rw [found]
          refine Iff.trans ?_ (or_iff_right (mt sup.mpr h)).symm
          refine Iff.trans ?_ (pts.any nd Sup)
          exact exists_congr fun x => and_congr_right fun _ => all x.val
      · have e : i.val = s.files.val.length := by omega
        exact .inl ⟨v, ite_eq_right (mt ShapeBound.below.mp lt), by omega, fun j f hf =>
          before j f (e ▸ (List.getElem?_eq_some_iff.mp hf).1) hf⟩⟩)
    (alloc.vec.Vec.new Bool) ⟨0, by decide⟩ ⟨rfl, Nat.zero_le _, fun j _ below => by simp at below⟩
  exact ⟨v, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨supplies, run0, run1⟩⟩, len', fun i f here =>
    (marks' i f here).trans (uses rs nd linked.sound options here)⟩

/-- What a file sees is a file of the set. -/
theorem visible_there (linked : Linked s) {f options n} (mem : f ∈ s.files.val) (h : Visible s.files.val f options n) :
    n ∈ s.files.val.map (·.name) := by
  have all : ∀ {g : File} {n}, g ∈ s.files.val → n ∈ imported g → n ∈ s.files.val.map (·.name) := fun mem m =>
    Classical.byContradiction fun gone => incomplete mem m gone linked.complete
  rcases h with rfl | h
  · exact List.mem_map.mpr ⟨f, mem, rfl⟩
  · cases h with
    | direct m => exact all mem (List.mem_append_left _ m)
    | option _ m => exact all mem (List.mem_append_right _ m)
    | onward _ hg _ e => exact all hg (List.mem_append_left _ (List.mem_of_getElem? e))

/-- Whether application types in one file can use those of another. -/
theorem sees_known (linked : Linked s) {i : Std.Usize} (lt : i.val < s.files.val.length) (other : Option Std.Usize)
    (inside : ∀ k, other = some k → k.val < s.files.val.length) :
    ∃ b, descriptor.extensions.Schema.sees s i other = .ok b ∧
      (b = true ↔ ∃ k g, other = some k ∧ s.files.val[k.val]? = some g ∧ Visible s.files.val s.files.val[i.val] false g.name) := by
  obtain ⟨v, run, len, marks⟩ := only_known s other inside
  obtain ⟨w, run', len', seen⟩ := users_known linked v len false
  have lt' : i.val < w.val.length := len' ▸ lt
  refine ⟨w.val[i.val], on_ok.mpr ⟨v, run, on_ok.mpr ⟨w, run', ShapeBound.index_eq _ i lt'⟩⟩, ?_⟩
  have := seen i.val _ (List.getElem?_eq_getElem lt)
  simp only [Flagged, List.getElem?_eq_getElem lt', Option.some.injEq] at this
  rw [this]
  constructor
  · rintro ⟨n, ⟨j, g, eg, rfl, m⟩, vis⟩
    obtain ⟨k, e, rfl⟩ := (marks j).mp m
    exact ⟨k, g, e, eg, vis⟩
  · rintro ⟨k, g, e, eg, vis⟩
    exact ⟨g.name, ⟨k.val, g, eg, rfl, (marks _).mpr ⟨k, e, rfl⟩⟩, vis⟩
end

#print axioms users_known
end AuthzProof.SchemaRules
