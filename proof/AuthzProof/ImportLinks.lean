module
public import AuthzProof.NestingReads

/-! Imports resolve to positions exactly when every file rests on files that are there. -/

@[expose] public section
open Aeneas.Bounded authz
open descriptor.schema (File)
open AuthzProof.ImportOrder (row places Settles Ordered arrange_exact)
open AuthzProof.NameTables (Numbers spellings)

namespace AuthzProof.SchemaRules
open Gives

/-! ## Lists without repeats -/

theorem nodup_le {α : Type} : ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length := by
  classical
  intro l; induction l with
  | nil => intros; simp
  | cons a l ih =>
    intro m nd sub
    obtain ⟨na, nd⟩ := List.nodup_cons.mp nd
    have mem := sub a (by simp)
    have := ih (m := m.erase a) nd fun x hx => (List.mem_erase_of_ne (by rintro rfl; exact na hx)).mpr (sub x (by simp [hx]))
    rw [List.length_erase_of_mem mem] at this
    have : 0 < m.length := List.length_pos_of_mem mem
    simp; omega

theorem nodup_full {α : Type} : ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) → m.length ≤ l.length → m.Nodup ∧ ∀ x ∈ m, x ∈ l := by
  classical
  intro l; induction l with
  | nil => intro m _ _ le; cases m <;> simp_all
  | cons a l ih =>
    intro m nd sub le
    obtain ⟨na, nd⟩ := List.nodup_cons.mp nd
    have mem := sub a (by simp)
    obtain ⟨nd', sub'⟩ := ih (m := m.erase a) nd (fun x hx => (List.mem_erase_of_ne (by rintro rfl; exact na hx)).mpr (sub x (by simp [hx])))
      (by rw [List.length_erase_of_mem mem]; simp at le; omega)
    have p := List.perm_cons_erase mem
    refine ⟨p.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun h => na (sub' a h), nd'⟩), fun x hx => ?_⟩
    rcases List.mem_cons.mp (p.mem_iff.mp hx) with rfl | h
    · simp
    · simp [sub' x h]

theorem on_ok {α β : Type} {x : Result α} {g : α → Result β} {b : β} : (x >>= g) = .ok b ↔ ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x <;> simp

/-- A loop over a list takes one turn for each item and one to stop. -/
theorem loop_list {α σ γ : Type} (body : core.slice.iter.Iter α × σ → Result (ControlFlow (core.slice.iter.Iter α × σ) γ)) (xs : List α) (s : σ) :
    loop body (⟨xs⟩, s) = iterate body (xs.length + 1) (⟨xs⟩, s) := rfl

/-! ## Names and positions -/

/-- What a file imports, last what it imports only for options. -/
def imported (f : File) : List Str := f.dependencies.val ++ f.option_dependencies.val

/-- The name of the file at a position. -/
def nameAt (files : List File) (i : Std.Usize) : Option Str := files[i.val]?.map (·.name)

/-- Positions that stand for these names. -/
def Point (files : List File) (is : List Std.Usize) (ns : List Str) : Prop := is.map (nameAt files) = ns.map some

theorem Point.name {files is ns} (h : Point files is ns) {i} (m : i ∈ is) : ∃ n ∈ ns, nameAt files i = some n := by
  have : nameAt files i ∈ ns.map some := h ▸ List.mem_map.mpr ⟨i, m, rfl⟩
  obtain ⟨n, m, e⟩ := List.mem_map.mp this
  exact ⟨n, m, e.symm⟩

theorem Point.place {files is ns} (h : Point files is ns) {n} (m : n ∈ ns) : ∃ i ∈ is, nameAt files i = some n := by
  have : some n ∈ is.map (nameAt files) := h ▸ List.mem_map.mpr ⟨n, m, rfl⟩
  exact List.mem_map.mp this

theorem Point.append {files is js ns ms} (h : Point files is ns) (k : Point files js ms) : Point files (is ++ js) (ns ++ ms) := by
  unfold Point at *; rw [List.map_append, h, k, List.map_append]

/-- The file with a name, by the table. -/
theorem file_found {files : List File} {t} (h : Numbers t (spellings (·.name) files)) (id : Str) :
    (∃ i, descriptor.schema.table.Table.find t id.bytes = .ok (some i) ∧ nameAt files i = some id) ∨
    (descriptor.schema.table.Table.find t id.bytes = .ok none ∧ id ∉ files.map (·.name)) := by
  obtain ⟨r, run, spec⟩ := NameTables.search (before := []) (after := []) (by simpa using h) id
  cases r with
  | none => exact .inr ⟨run, fun m => by obtain ⟨f, m, e⟩ := List.mem_map.mp m; exact spec f m e⟩
  | some i =>
    obtain ⟨x, here, e⟩ := spec.2.1 (Nat.zero_le _) (by simpa using spec.1)
    exact .inl ⟨i, run, by simp only [List.length_nil, Nat.sub_zero] at here; simp [nameAt, here, e]⟩

theorem find_each {files : List File} {t} (h : Numbers t (spellings (·.name) files)) : ∀ (wanted : List Str) (found : Vec Std.Usize),
    found.val.length + wanted.length < UScalarTy.Usize.size →
    (∃ w is, loop (fun x => descriptor.schema.imports.find_all_loop.body t x.1 x.2) (⟨wanted⟩, found) = .ok (.Ok (), w) ∧
      w.val = found.val ++ is ∧ Point files is wanted) ∨
    (∃ w, loop (fun x => descriptor.schema.imports.find_all_loop.body t x.1 x.2) (⟨wanted⟩, found) = .ok (.Err .InvalidImport, w) ∧
      ∃ n ∈ wanted, n ∉ files.map (·.name)) := by
  intro wanted
  simp only [loop_list]
  induction wanted with
  | nil => intro found _; exact .inl ⟨found, [], rfl, by simp, rfl⟩
  | cons n wanted ih =>
    intro found room
    simp only [List.length_cons] at room
    rcases file_found h n with ⟨i, run, here⟩ | ⟨run, gone⟩
    · have fits : found.val.length + 1 < UScalarTy.Usize.size := by omega
      let more : Vec Std.Usize := ⟨found.val ++ [i], by simpa using fits⟩
      have step : descriptor.schema.imports.find_all_loop.body t ⟨n :: wanted⟩ found = .ok (.cont (⟨wanted⟩, more)) := by
        refine on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, textAsBytes _, on_ok.mpr ⟨_, run, ?_⟩⟩⟩
        exact on_ok.mpr ⟨more, alloc.vec.Vec.push_of_lt _ _ fits, rfl⟩
      rcases ih more (by simp [more]; omega) with ⟨w, is, run, val, pts⟩ | ⟨w, run, m, mem, gone⟩
      · exact .inl ⟨w, i :: is, by rw [List.length_cons, iterate, step]; exact run, by simp [val, more], by
          unfold Point at *; rw [List.map_cons, here, pts, List.map_cons]⟩
      · exact .inr ⟨w, by rw [List.length_cons, iterate, step]; exact run, m, by simp [mem], gone⟩
    · have step : descriptor.schema.imports.find_all_loop.body t ⟨n :: wanted⟩ found = .ok (.done (.Err .InvalidImport, found)) :=
        on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, textAsBytes _, on_ok.mpr ⟨_, run, rfl⟩⟩⟩
      exact .inr ⟨found, by rw [List.length_cons, iterate, step], n, by simp, gone⟩

/-! ## Which files settle -/

/-- Each file's imports, by position. -/
def Rows (files done : List File) (rows : List (Vec Std.Usize)) : Prop :=
  rows.map (fun v => v.val.map (nameAt files)) = done.map fun f => (imported f).map some

variable {files : List File} {rows : List (Vec Std.Usize)}

theorem Rows.length {done} (h : Rows files done rows) : rows.length = done.length := by simpa using congrArg List.length h

theorem Rows.at_ (h : Rows files files rows) {i : Nat} {f} (here : files[i]? = some f) :
    ∃ v, rows[i]? = some v ∧ Point files v.val (imported f) ∧ row rows i = places v := by
  have e := congrArg (·[i]?) h
  simp only [List.getElem?_map, here, Option.map_some] at e
  obtain ⟨v, at_, e⟩ := Option.map_eq_some_iff.mp e
  exact ⟨v, at_, e, by simp [row, at_, places]⟩

/-- A position a file imports holds a file with an imported name. -/
theorem Rows.target (h : Rows files files rows) {i j f} (here : files[i]? = some f) (m : j ∈ row rows i) :
    ∃ g, files[j]? = some g ∧ g.name ∈ imported f := by
  obtain ⟨v, _, pts, e⟩ := h.at_ here
  rw [e] at m
  obtain ⟨k, inside, rfl⟩ := List.mem_map.mp m
  obtain ⟨n, mem, e⟩ := pts.name inside
  obtain ⟨g, at_, e⟩ := Option.map_eq_some_iff.mp e
  exact ⟨g, at_, e ▸ mem⟩

theorem Rows.source (h : Rows files files rows) {i f n} (here : files[i]? = some f) (m : n ∈ imported f) :
    ∃ j g, j ∈ row rows i ∧ files[j]? = some g ∧ g.name = n := by
  obtain ⟨v, _, pts, e⟩ := h.at_ here
  obtain ⟨k, m, e'⟩ := pts.place m
  obtain ⟨g, at_, e'⟩ := Option.map_eq_some_iff.mp e'
  exact ⟨k.val, g, by rw [e]; exact List.mem_map.mpr ⟨k, m, rfl⟩, at_, e'⟩

theorem settles_lt {imports n i} (h : Settles imports n i) : i < n := by cases h; assumption

theorem settles_rests (h : Rows files files rows) {i} (s : Settles (row rows) files.length i) : ∀ f, files[i]? = some f → Rests files f.name := by
  induction s with
  | file _ _ ih =>
    intro f here
    have all : ∀ n ∈ imported f, Rests files n := fun n m => by
      obtain ⟨j, g, to, at_, rfl⟩ := h.source here m; exact ih j to g at_
    exact .file (List.mem_of_getElem? here) (fun n m => all n (List.mem_append_left _ m)) fun n m => all n (List.mem_append_right _ m)

theorem same_place (nd : (files.map (·.name)).Nodup) {i j : Nat} {f g} (hi : files[i]? = some f) (hj : files[j]? = some g) (e : f.name = g.name) :
    i = j := by
  obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  exact (List.Nodup.getElem_inj (xs := files.map (·.name)) nd (hi := by simpa using li) (hj := by simpa using lj)).mp (by simpa using e)

theorem rests_settles (h : Rows files files rows) (nd : (files.map (·.name)).Nodup) {n} (r : Rests files n) :
    ∀ i f, files[i]? = some f → f.name = n → Settles (row rows) files.length i := by
  induction r with
  | @file f mem _ _ ih1 ih2 =>
    intro i g here e
    obtain ⟨j, at_⟩ := List.getElem?_of_mem mem
    cases same_place nd here at_ e
    cases here.symm.trans at_
    refine .file (List.getElem?_eq_some_iff.mp here).1 fun k m => ?_
    obtain ⟨g, at_, m⟩ := h.target here m
    rcases List.mem_append.mp m with m | m
    · exact ih1 _ m k g at_ rfl
    · exact ih2 _ m k g at_ rfl

theorem Rests.there {n} (r : Rests files n) : n ∈ files.map (·.name) := by
  cases r with | file mem _ _ => exact List.mem_map.mpr ⟨_, mem, rfl⟩

/-- A file that imports what is not there rests on nothing. -/
theorem incomplete {f n} (mem : f ∈ files) (m : n ∈ imported f) (gone : n ∉ files.map (·.name)) : ¬ Complete files := by
  intro ⟨nd, all⟩
  obtain ⟨i, here⟩ := List.getElem?_of_mem mem
  have key : ∀ {k}, Rests files k → k = f.name → Rests files n := by
    intro k r e
    cases r with
    | @file g mem' ds os =>
      obtain ⟨j, at_⟩ := List.getElem?_of_mem mem'
      cases same_place nd at_ here e
      cases here.symm.trans at_
      rcases List.mem_append.mp m with m | m
      · exact ds n m
      · exact os n m
  exact gone (key (all f mem) rfl).there

/-! ## The links -/

/-- Where each file's imports are, and an order that has every file once, after all it imports. -/
structure Linking (files : List File) (l : descriptor.schema.imports.Links) : Prop where
  rows : Rows files files l.imports.val
  once : (places l.order).Nodup
  order : Ordered (row l.imports.val) (places l.order)
  all : ∀ i, i ∈ places l.order ↔ i < files.length

theorem ordered {files : Slice File} {t} {w : Vec (Vec Std.Usize)} (nd : (files.val.map (·.name)).Nodup) (small : files.val.length ≤ 16777216)
    (few : ∀ f ∈ files.val, (imported f).length ≤ 33554432) (rows : Rows files.val files.val w.val) :
    (Complete files.val ∧ ∃ l, descriptor.schema.imports.Links.resolve_loop.body files t ⟨[]⟩ w = .ok (.done (.Ok l)) ∧ Linking files.val l) ∨
    (¬ Complete files.val ∧ descriptor.schema.imports.Links.resolve_loop.body files t ⟨[]⟩ w = .ok (.done (.Err .InvalidImport))) := by
  have len := rows.length
  have within : ∀ i, w.val.length ≤ i → row w.val i = [] := fun i le => by simp [row, List.getElem?_eq_none le]
  have there : ∀ i, i < w.val.length → ∃ f, files.val[i]? = some f := fun i lt => ⟨_, List.getElem?_eq_getElem (len ▸ lt)⟩
  obtain ⟨order, run, once, ord, all⟩ := arrange_exact (alloc.vec.Vec.deref w) 33554432 (fun i j m => by
      by_cases lt : i < w.val.length
      · obtain ⟨f, here⟩ := there i lt
        obtain ⟨g, at_, _⟩ := rows.target here m
        exact len ▸ (List.getElem?_eq_some_iff.mp at_).1
      · have : j ∈ row w.val i := m
        rw [within i (Nat.le_of_not_lt lt)] at this; cases this)
    (fun i => by
      by_cases lt : i < w.val.length
      · obtain ⟨f, here⟩ := there i lt
        obtain ⟨v, _, pts, e⟩ := rows.at_ here
        have : (places v).length = (imported f).length := by simpa [places] using congrArg List.length pts
        exact (congrArg List.length e).trans this ▸ few f (List.mem_of_getElem? here)
      · exact (congrArg List.length (within i (Nat.le_of_not_lt lt))) ▸ Nat.zero_le _)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show w.val.length + 1 ≤ 16777217 by omega)) (by decide))
  have all : ∀ f, f ∈ places order ↔ Settles (row w.val) files.val.length f := fun f => len ▸ all f
  have full : (∀ i, i < files.val.length → i ∈ places order) ↔ order.val.length = files.val.length := by
    have sub : ∀ i ∈ places order, i ∈ List.range files.val.length := fun i m => List.mem_range.mpr (settles_lt ((all i).mp m))
    have size : (places order).length = order.val.length := by simp [places]
    constructor
    · intro every
      have a := nodup_le once sub
      have b := nodup_le List.nodup_range fun i m => every i (List.mem_range.mp m)
      simp only [List.length_range] at a b; omega
    · intro e i lt
      exact (nodup_full once sub (by simp [size, e])).2 i (List.mem_range.mpr lt)
  have ended : ∀ {o}, o = (if order.val.length = files.val.length then .Ok { imports := w, order } else .Err .InvalidImport) →
      descriptor.schema.imports.Links.resolve_loop.body files t ⟨[]⟩ w = .ok (.done o) := by
    intro o e
    refine on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, run, ?_⟩⟩
    subst e
    by_cases h : order.val.length = files.val.length
    · rw [ite_eq_left h]
      exact ite_eq_right (by simp only [bne_iff_ne, ne_eq, Classical.not_not]; exact UScalar.val_inj (by simpa using h))
    · rw [ite_eq_right h]
      exact ite_eq_left (by simp only [bne_iff_ne, ne_eq]; exact fun e => h (by simpa using congrArg (·.val) e))
  by_cases h : order.val.length = files.val.length
  · refine .inl ⟨⟨nd, fun f m => ?_⟩, _, ended (ite_eq_left h).symm, rows, once, ord, fun i => ⟨fun m => (settles_lt ((all i).mp m)), full.mpr h i⟩⟩
    obtain ⟨i, here⟩ := List.getElem?_of_mem m
    exact settles_rests rows ((all i).mp (full.mpr h i (List.getElem?_eq_some_iff.mp here).1)) f here
  · refine .inr ⟨fun c => h (full.mp fun i lt => (all i).mpr ?_), ended (ite_eq_right h).symm⟩
    exact rests_settles rows nd (c.2 _ (List.getElem_mem lt)) i _ (List.getElem?_eq_getElem lt) rfl

theorem resolve_each {files : Slice File} {t} (h : Numbers t (spellings (·.name) files.val)) (nd : (files.val.map (·.name)).Nodup)
    (small : files.val.length ≤ 16777216) (few : ∀ f ∈ files.val, (imported f).length ≤ 33554432) :
    ∀ (xs done : List File) (w : Vec (Vec Std.Usize)), files.val = done ++ xs → Rows files.val done w.val →
    (Complete files.val ∧ ∃ l, loop (fun x => descriptor.schema.imports.Links.resolve_loop.body files t x.1 x.2) (⟨xs⟩, w) = .ok (.Ok l) ∧ Linking files.val l) ∨
    (¬ Complete files.val ∧ loop (fun x => descriptor.schema.imports.Links.resolve_loop.body files t x.1 x.2) (⟨xs⟩, w) = .ok (.Err .InvalidImport)) := by
  intro xs
  simp only [loop_list]
  induction xs with
  | nil =>
    intro done w split rows
    rw [List.append_nil] at split
    subst split
    rcases ordered (t := t) nd small few rows with ⟨c, l, run, links⟩ | ⟨c, run⟩
    · exact .inl ⟨c, l, by simp [iterate, run], links⟩
    · exact .inr ⟨c, by simp [iterate, run]⟩
  | cons f xs ih =>
    intro done w split rows
    have mem : f ∈ files.val := by rw [split]; simp
    have bound := few f mem
    simp only [imported, List.length_append] at bound
    have wide : 33554432 < UScalarTy.Usize.size := by decide
    have bad : ∀ n ∈ imported f, n ∉ files.val.map (·.name) → descriptor.schema.imports.Links.resolve_loop.body files t ⟨f :: xs⟩ w = .ok (.done (.Err .InvalidImport)) →
        ¬ Complete files.val ∧ iterate (fun x => descriptor.schema.imports.Links.resolve_loop.body files t x.1 x.2) ((f :: xs).length + 1) (⟨f :: xs⟩, w) =
          .ok (.Err .InvalidImport) :=
      fun n m gone step => ⟨incomplete mem m gone, by rw [List.length_cons, iterate, step]⟩
    rcases find_each h f.dependencies.val (alloc.vec.Vec.new _) (by simp; omega) with ⟨a, is, run1, v1, p1⟩ | ⟨a, run1, n, m, gone⟩
    · have v1 : a.val = is := v1
      have la : a.val.length = f.dependencies.val.length := by simpa [v1] using congrArg List.length p1
      rcases find_each h f.option_dependencies.val a (by omega) with ⟨b, js, run2, v2, p2⟩ | ⟨b, run2, n, m, gone⟩
      · have fits : w.val.length + 1 < UScalarTy.Usize.size := by
          have := rows.length; have := congrArg List.length split; simp only [List.length_append, List.length_cons] at this
          exact Nat.lt_of_le_of_lt (show _ ≤ 16777216 by omega) (by decide)
        let more : Vec (Vec Std.Usize) := ⟨w.val ++ [b], by simpa using fits⟩
        have step : descriptor.schema.imports.Links.resolve_loop.body files t ⟨f :: xs⟩ w = .ok (.cont (⟨xs⟩, more)) := by
          refine on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, run1, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, run2, on_ok.mpr ⟨_, rfl, ?_⟩⟩⟩⟩⟩
          exact on_ok.mpr ⟨more, alloc.vec.Vec.push_of_lt _ _ fits, rfl⟩
        have grown : Rows files.val (done ++ [f]) more.val := by
          have pts : Point files.val b.val (imported f) := by rw [v2, v1]; exact p1.append p2
          unfold Rows Point at *
          simp only [more, List.map_append, List.map_cons, List.map_nil, rows, pts]
        rcases ih (done ++ [f]) more (by rw [split]; simp) grown with ⟨c, l, run, links⟩ | ⟨c, run⟩
        · exact .inl ⟨c, l, by rw [List.length_cons, iterate, step]; exact run, links⟩
        · exact .inr ⟨c, by rw [List.length_cons, iterate, step]; exact run⟩
      · exact .inr (bad n (List.mem_append_right _ m) gone
          (on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, run1, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, run2, rfl⟩⟩⟩⟩))
    · exact .inr (bad n (List.mem_append_left _ m) gone (on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, run1, rfl⟩⟩))

/-- Resolving the imports succeeds exactly for a complete set. -/
theorem resolve_exact {files : Slice File} {t} (h : Numbers t (spellings (·.name) files.val)) (nd : (files.val.map (·.name)).Nodup)
    (small : files.val.length ≤ 16777216) (few : ∀ f ∈ files.val, (imported f).length ≤ 33554432) :
    (Complete files.val ∧ ∃ l, descriptor.schema.imports.Links.resolve files t = .ok (.Ok l) ∧ Linking files.val l) ∨
    (¬ Complete files.val ∧ descriptor.schema.imports.Links.resolve files t = .ok (.Err .InvalidImport)) :=
  resolve_each h nd small few files.val [] (alloc.vec.Vec.new _) rfl rfl

#print axioms resolve_exact
end AuthzProof.SchemaRules
