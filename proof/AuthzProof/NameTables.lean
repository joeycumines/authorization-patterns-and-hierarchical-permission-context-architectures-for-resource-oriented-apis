module
public import AuthzProof.Prefix
public import AuthzProof.Scan
public import AuthzProof.Table

/-! A schema numbers its files, and its declarations, in one table each.

    A pass over the names either numbers every one of them in order or refuses
    them, and it refuses exactly when two are spelled the same. -/

@[expose] public section
open Aeneas.Bounded authz authz.descriptor
open core.slice.iter (Iter)
namespace AuthzProof.NameTables
open Table (Bytes Holds Short spelled)

/-- The table holds these names in this order. -/
def Numbers (t : schema.table.Table) (ks : List Bytes) : Prop := Holds t ∧ spelled t = ks

theorem Numbers.distinct {t ks} (h : Numbers t ks) : ks.Nodup := h.2 ▸ h.1.distinct

theorem nothing : ∃ t, schema.table.Table.new = .ok t ∧ Numbers t [] :=
  let ⟨t, e, s, h⟩ := Table.new_exact
  ⟨t, e, h, s⟩

/-- What the names of a list of declarations spell. -/
abbrev spellings {α : Type} (name : α → Str) (xs : List α) : List Bytes := xs.map fun x => (name x).bytes.val

/-- A list whose names a table can number: no two alike, each short, and not too many. -/
structure Named {α : Type} (key : α → Str) (xs : List α) : Prop where
  apart : (spellings key xs).Nodup
  short : ∀ x ∈ xs, Short (key x).bytes.val
  few : 2 * xs.length < UScalarTy.Usize.size

theorem insert_known {t ks} (h : Numbers t ks) (k : Slice Std.U8) (old : k.val ∈ ks) :
    ∃ i, schema.table.Table.insert t k = .ok ((i, false), t) := by
  obtain ⟨holds, rfl⟩ := h
  obtain ⟨j, hj, at_j⟩ := List.getElem_of_mem old
  have fits : j < UScalarTy.Usize.size := by
    have : (spelled t).length = t.keys.val.length := List.length_map ..
    have := t.keys.bound; omega
  exact ⟨⟨j, fits⟩, Table.insert_known holds k (by rw [List.getElem?_eq_getElem hj, at_j])⟩

theorem insert_new {t ks} (h : Numbers t ks) (k : Slice Std.U8) (new : k.val ∉ ks)
    (room : 2 * ks.length + 1 < UScalarTy.Usize.size) (short : Short k.val) :
    ∃ i t', schema.table.Table.insert t k = .ok ((i, true), t') ∧ Numbers t' (ks ++ [k.val]) := by
  obtain ⟨holds, rfl⟩ := h
  obtain ⟨i, t', run, _, grown, holds'⟩ := Table.insert_new holds k new room short
  exact ⟨i, t', run, holds', grown⟩

theorem add_known {t ks} (h : Numbers t ks) (n : Str) (e) (old : n.bytes.val ∈ ks) :
    schema.add_name t n e = .ok (.Err e, t) := by
  obtain ⟨holds, rfl⟩ := h
  obtain ⟨j, hj, at_j⟩ := List.getElem_of_mem old
  have fits : j < UScalarTy.Usize.size := by
    have : (spelled t).length = t.keys.val.length := List.length_map ..
    have := t.keys.bound; omega
  have here : (spelled t)[(⟨j, fits⟩ : Std.Usize).val]? = some n.bytes.val := by
    rw [List.getElem?_eq_getElem hj, at_j]
  unfold schema.add_name
  simp [textAsBytes, Table.insert_known holds n.bytes here]

theorem add_new {t ks} (h : Numbers t ks) (n : Str) (e) (new : n.bytes.val ∉ ks)
    (room : 2 * ks.length + 1 < UScalarTy.Usize.size) (short : Short n.bytes.val) :
    ∃ t', schema.add_name t n e = .ok (.Ok (), t') ∧ Numbers t' (ks ++ [n.bytes.val]) := by
  obtain ⟨holds, rfl⟩ := h
  obtain ⟨i, t', run, _, grown, holds'⟩ := Table.insert_new holds n.bytes new room short
  refine ⟨t', ?_, holds', grown⟩
  unfold schema.add_name
  simp [textAsBytes, run]

/-- A loop that adds a name each turn and ends at the first one it knows. -/
theorem numbering {α γ : Type} (name : α → Str) (e : RegistrationError)
    (body : Iter α × schema.table.Table → Result (ControlFlow (Iter α × schema.table.Table) γ))
    (yes no : schema.table.Table → γ)
    (last : ∀ t, body (⟨[]⟩, t) = .ok (.done (yes t)))
    (known : ∀ x xs t t', schema.add_name t (name x) e = .ok (.Err e, t') → body (⟨x :: xs⟩, t) = .ok (.done (no t')))
    (new : ∀ x xs t t', schema.add_name t (name x) e = .ok (.Ok (), t') → body (⟨x :: xs⟩, t) = .ok (.cont (⟨xs⟩, t')))
    (xs : List α) {t ks} (h : Numbers t ks) (room : 2 * (ks.length + xs.length) < UScalarTy.Usize.size)
    (short : ∀ x ∈ xs, Short (name x).bytes.val) :
    (∃ t', loop body (⟨xs⟩, t) = .ok (yes t') ∧ Numbers t' (ks ++ spellings name xs)) ∨
    (∃ t', loop body (⟨xs⟩, t) = .ok (no t') ∧ ¬ (ks ++ spellings name xs).Nodup) := by
  change (∃ t', iterate body (xs.length + 1) (⟨xs⟩, t) = _ ∧ _) ∨ (∃ t', iterate body (xs.length + 1) (⟨xs⟩, t) = _ ∧ _)
  induction xs generalizing t ks with
  | nil => exact .inl ⟨t, by simp [iterate, last], by simpa using h⟩
  | cons x xs ih =>
    simp only [List.length_cons] at room
    by_cases old : (name x).bytes.val ∈ ks
    · refine .inr ⟨t, by simp [iterate, known x xs t t (add_known h _ e old)], fun nd => ?_⟩
      exact (List.nodup_append.mp nd).2.2 _ old _ (by simp) rfl
    · obtain ⟨t', run, h'⟩ := add_new h (name x) e old (by omega) (short x (by simp))
      have := ih h' (by simp; omega) fun y m => short y (by simp [m])
      simp only [List.append_assoc, List.singleton_append] at this
      rw [List.length_cons, iterate, new x xs t t' run]
      exact this

/-! ## The passes of a schema -/

variable {t : schema.table.Table} {ks : List Bytes}

theorem name_messages (h : Numbers t ks) (xs : Slice schema.Message) (room : 2 * (ks.length + xs.val.length) < UScalarTy.Usize.size)
    (short : ∀ x ∈ xs.val, Short x.name.bytes.val) :
    (∃ t', schema.name_messages t xs = .ok (.Ok (), t') ∧ Numbers t' (ks ++ spellings (·.name) xs.val)) ∨
    (∃ t', schema.name_messages t xs = .ok (.Err .DuplicateSymbol, t') ∧ ¬ (ks ++ spellings (·.name) xs.val).Nodup) := by
  refine numbering (·.name) .DuplicateSymbol (fun x => schema.name_messages_loop.body x.1 x.2) (.Ok (), ·) (.Err .DuplicateSymbol, ·)
    (fun _ => rfl) (fun x xs t t' run => ?_) (fun x xs t t' run => ?_) xs.val h room short
  all_goals
    unfold schema.name_messages_loop.body
    refine (bind_ok ..).trans ?_
    dsimp only
    rw [run]; rfl

theorem name_services (h : Numbers t ks) (xs : Slice schema.Service) (room : 2 * (ks.length + xs.val.length) < UScalarTy.Usize.size)
    (short : ∀ x ∈ xs.val, Short x.name.bytes.val) :
    (∃ t', schema.name_services t xs = .ok (.Ok (), t') ∧ Numbers t' (ks ++ spellings (·.name) xs.val)) ∨
    (∃ t', schema.name_services t xs = .ok (.Err .DuplicateSymbol, t') ∧ ¬ (ks ++ spellings (·.name) xs.val).Nodup) := by
  refine numbering (·.name) .DuplicateSymbol (fun x => schema.name_services_loop.body x.1 x.2) (.Ok (), ·) (.Err .DuplicateSymbol, ·)
    (fun _ => rfl) (fun x xs t t' run => ?_) (fun x xs t t' run => ?_) xs.val h room short
  all_goals
    unfold schema.name_services_loop.body
    refine (bind_ok ..).trans ?_
    dsimp only
    rw [run]; rfl

theorem name_enums (h : Numbers t ks) (xs : Slice schema.Enum) (room : 2 * (ks.length + xs.val.length) < UScalarTy.Usize.size)
    (short : ∀ x ∈ xs.val, Short x.name.bytes.val) :
    (∃ t', schema.name_enums t xs = .ok (.Ok (), t') ∧ Numbers t' (ks ++ spellings (·.name) xs.val)) ∨
    (∃ t', schema.name_enums t xs = .ok (.Err .DuplicateSymbol, t') ∧ ¬ (ks ++ spellings (·.name) xs.val).Nodup) := by
  refine numbering (·.name) .DuplicateSymbol (fun x => schema.name_enums_loop.body x.1 x.2) (.Ok (), ·) (.Err .DuplicateSymbol, ·)
    (fun _ => rfl) (fun x xs t t' run => ?_) (fun x xs t t' run => ?_) xs.val h room short
  all_goals
    unfold schema.name_enums_loop.body
    refine (bind_ok ..).trans ?_
    dsimp only
    rw [run]; rfl

/-- Files are numbered in order, unless two have the same name. -/
theorem name_files (s : schema.Schema) (room : 2 * s.files.val.length < UScalarTy.Usize.size)
    (short : ∀ f ∈ s.files.val, Short f.name.bytes.val) :
    (∃ t, s.name_files = .ok (.Ok t) ∧ Numbers t (spellings (·.name) s.files.val)) ∨
    (s.name_files = .ok (.Err .InvalidImport) ∧ ¬ (spellings (·.name) s.files.val).Nodup) := by
  obtain ⟨t, e, h⟩ := nothing
  have : _ ∨ _ := numbering (·.name) .InvalidImport (fun x => schema.Schema.name_files_loop.body x.1 x.2) .Ok (fun _ => .Err .InvalidImport)
    (fun _ => rfl) (fun x xs t t' run => by
      unfold schema.Schema.name_files_loop.body
      refine (bind_ok ..).trans ?_
      dsimp only
      rw [run]; rfl) (fun x xs t t' run => by
      unfold schema.Schema.name_files_loop.body
      refine (bind_ok ..).trans ?_
      dsimp only
      rw [run]; rfl) s.files.val h (by simpa using room) short
  unfold schema.Schema.name_files
  rw [e]
  rcases this with ⟨t', run, h'⟩ | ⟨_, run, bad⟩
  · exact .inl ⟨t', run, by simpa using h'⟩
  · exact .inr ⟨run, by simpa using bad⟩

/-- What a schema declares by name: its messages, then its services, then its enums. -/
def declared (s : schema.Schema) : List Bytes :=
  spellings (·.name) s.messages.val ++ spellings (·.name) s.services.val ++ spellings (·.name) s.enums.val

/-- Declarations are numbered in order, unless two have the same name. -/
theorem name_symbols (s : schema.Schema) (room : 2 * (declared s).length < UScalarTy.Usize.size) (short : ∀ k ∈ declared s, Short k) :
    (∃ t, s.name_symbols = .ok (.Ok t) ∧ Numbers t (declared s)) ∨
    (s.name_symbols = .ok (.Err .DuplicateSymbol) ∧ ¬ (declared s).Nodup) := by
  have here {α : Type} (name : α → Str) {xs : List α} {x} (m : x ∈ xs) : (name x).bytes.val ∈ spellings name xs :=
    List.mem_map.mpr ⟨x, m, rfl⟩
  simp only [declared, List.length_append, List.length_map] at room
  simp only [declared, List.mem_append] at short
  obtain ⟨t, e, h⟩ := nothing
  unfold schema.Schema.name_symbols
  rw [e, bind_ok]
  rcases name_messages h (alloc.vec.Vec.deref s.messages) (by simp; omega) (fun x m => short _ (.inl (.inl (here _ m)))) with
    ⟨t1, run, h1⟩ | ⟨t1, run, bad⟩
  · rcases name_services h1 (alloc.vec.Vec.deref s.services) (by simp; omega) (fun x m => short _ (.inl (.inr (here _ m)))) with
      ⟨t2, run2, h2⟩ | ⟨t2, run2, bad⟩
    · rcases name_enums h2 (alloc.vec.Vec.deref s.enums) (by simp; omega) (fun x m => short _ (.inr (here _ m))) with
        ⟨t3, run3, h3⟩ | ⟨t3, run3, bad⟩
      · refine .inl ⟨t3, ?_, by simpa [declared] using h3⟩
        simp only [run, run2, run3, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      · refine .inr ⟨?_, by simpa [declared] using bad⟩
        simp only [run, run2, run3, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]; rfl
    · refine .inr ⟨?_, fun nd => bad ?_⟩
      · simp only [run, run2, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]; rfl
      · simpa using (List.nodup_append.mp nd).1
  · refine .inr ⟨?_, fun nd => bad ?_⟩
    · simp only [run, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]; rfl
    · simpa using (List.nodup_append.mp (List.nodup_append.mp nd).1).1

/-! ## Where a name is -/

/-- The tables of a schema number what it holds. -/
class Indexed (s : schema.Schema) : Prop where
  files : Numbers s.file_names (spellings (·.name) s.files.val)
  symbols : Numbers s.symbols (declared s)

/-- The position of the item with this name, or nothing if no item has it. -/
def At {α : Type} (name : α → Str) (id : Str) (xs : List α) : Option Std.Usize → Prop
  | some i => ∃ x, xs[i.val]? = some x ∧ name x = id
  | none => ∀ x ∈ xs, name x ≠ id

theorem spelled_alike {a b : Str} (h : a.bytes.val = b.bytes.val) : a = b := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
  exact congrArg Str.mk (Slice.val_inj h)

/-- In names without repeats, one position alone holds a name. -/
theorem alone {α : Type} {name : α → Str} {xs : List α} (nd : (spellings name xs).Nodup) {i j : Nat} {x y} (hi : xs[i]? = some x)
    (hj : xs[j]? = some y) (e : name x = name y) : i = j := by
  obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  exact (List.Nodup.getElem_inj nd (hi := by simpa using li) (hj := by simpa using lj)).mp (by simp [spellings, e])

theorem Indexed.message_names {s : schema.Schema} (h : Indexed s) : (spellings (·.name) s.messages.val).Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp h.symbols.distinct).1).1

theorem Indexed.service_names {s : schema.Schema} (h : Indexed s) : (spellings (·.name) s.services.val).Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp h.symbols.distinct).1).2.1

/-- In names without repeats, the item at a position is the first with its name. -/
theorem At.first {α : Type} {name : α → Str} {id : Str} {xs : List α} (nd : (spellings name xs).Nodup) {i : Std.Usize} {x}
    (at_ : xs[i.val]? = some x) (e : name x = id) : Scan.Lookup (fun x => name x = id) xs (some x) := by
  refine ⟨e, xs.take i.val, xs.drop (i.val + 1), ?_, fun y m same => ?_⟩
  · obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp at_
    rw [← List.drop_eq_getElem_cons lt, List.take_append_drop]
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
    rw [List.length_take] at hj
    rw [List.getElem_take] at same
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp at_
    have := List.pairwise_iff_getElem.mp nd j i.val (by simp; omega) (by simpa using lt) (by omega)
    simp only [List.getElem_map] at this
    exact this (congrArg (·.bytes.val) (same.trans e.symm))

/-- A search of the table, for names that stand between others. -/
theorem search {α : Type} {name : α → Str} {t} {before after : List Bytes} {xs : List α}
    (h : Numbers t (before ++ spellings name xs ++ after)) (id : Str) :
    ∃ r, schema.table.Table.find t id.bytes = .ok r ∧ match r with
      | none => ∀ x ∈ xs, name x ≠ id
      | some i => i.val < before.length + xs.length + after.length ∧
          (before.length ≤ i.val → i.val < before.length + xs.length → ∃ x, xs[i.val - before.length]? = some x ∧ name x = id) ∧
          (¬ (before.length ≤ i.val ∧ i.val < before.length + xs.length) → ∀ x ∈ xs, name x ≠ id) := by
  obtain ⟨r, run, some_, none_⟩ := Table.find_total h.1 id.bytes
  rw [h.2] at some_ none_
  refine ⟨r, run, ?_⟩
  cases r with
  | none =>
    intro x m e
    refine none_ rfl (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨x, m, ?_⟩)))
    exact congrArg (·.bytes.val) e
  | some i =>
    have here := some_ i rfl
    have lt := (List.getElem?_eq_some_iff.mp here).1
    simp only [List.length_append, List.length_map] at lt
    refine ⟨lt, fun le less => ?_, fun out x m e => ?_⟩
    · rw [List.append_assoc, List.getElem?_append_right le, List.getElem?_append_left (by simp; omega), List.getElem?_map] at here
      obtain ⟨x, at_, e⟩ := Option.map_eq_some_iff.mp here
      exact ⟨x, at_, spelled_alike e⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
      refine out ?_
      have : (spelled t)[before.length + j]? = some id.bytes.val := by
        rw [h.2, List.append_assoc, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
          List.getElem?_append_left (by simpa using hj), List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, e]
      have := h.1.position_unique this (h.2 ▸ here)
      omega

variable {s : schema.Schema}

theorem taken {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x := by
  rw [alloc.vec.Vec.index_usize_eq]
  exact Slice.index_usize_eq_ok_iff.mpr (List.getElem?_eq_some_iff.mp h)

theorem file_index (h : Indexed s) (id : Str) : ∃ r, s.file_index id = .ok r ∧ At (·.name) id s.files.val r := by
  obtain ⟨r, run, spec⟩ := search (before := []) (after := []) (by simpa using h.files) id
  refine ⟨r, run, ?_⟩
  cases r with
  | none => exact spec
  | some i => simpa [At] using spec.2.1 (by simp) (by simpa using spec.1)

theorem message_index (h : Indexed s) (id : Str) : ∃ r, s.message_index id = .ok r ∧ At (·.name) id s.messages.val r := by
  obtain ⟨r, run, spec⟩ := search (before := []) (after := spellings (·.name) s.services.val ++ spellings (·.name) s.enums.val)
    (by simpa [declared] using h.symbols) id
  unfold schema.Schema.message_index
  rw [show core.str.Str.as_bytes id = .ok id.bytes from rfl, bind_ok, run, bind_ok]
  cases r with
  | none => exact ⟨none, rfl, spec⟩
  | some i =>
    by_cases lt : i < alloc.vec.Vec.len s.messages
    · exact ⟨some i, by simp [lt], by simpa [At] using spec.2.1 (by simp) (by simpa using Table.below.mp lt)⟩
    · exact ⟨none, by simp [lt], spec.2.2 fun inside => lt (Table.below.mpr (by simpa using inside.2))⟩

theorem service_index (h : Indexed s) (id : Str) : ∃ r, s.service_index id = .ok r ∧ At (·.name) id s.services.val r := by
  obtain ⟨r, run, spec⟩ := search (before := spellings (·.name) s.messages.val) (after := spellings (·.name) s.enums.val)
    (by simpa [declared] using h.symbols) id
  have first : (alloc.vec.Vec.len s.messages).val = (spellings (·.name) s.messages.val).length := by simp
  unfold schema.Schema.service_index
  rw [show core.str.Str.as_bytes id = .ok id.bytes from rfl, bind_ok, run, bind_ok]
  cases r with
  | none => exact ⟨none, rfl, spec⟩
  | some i =>
    dsimp only at spec ⊢
    by_cases le : alloc.vec.Vec.len s.messages ≤ i
    · have le' : (alloc.vec.Vec.len s.messages).val ≤ i.val := le
      obtain ⟨d, sub, dv⟩ : ∃ d : Std.Usize, (i - alloc.vec.Vec.len s.messages : Result Std.Usize) = .ok d ∧
          d.val = i.val - (alloc.vec.Vec.len s.messages).val := ⟨_, UScalar.sub_of_le _ _ le', rfl⟩
      rw [ite_eq_left le, sub, bind_ok]
      by_cases lt : d < alloc.vec.Vec.len s.services
      · have := Table.below.mp lt
        refine ⟨some d, by simp [lt], ?_⟩
        have := spec.2.1 (by omega) (by omega)
        rwa [← first, ← dv] at this
      · refine ⟨none, by simp [lt], spec.2.2 fun inside => lt (Table.below.mpr ?_)⟩
        change d.val < s.services.val.length; omega
    · exact ⟨none, by simp [le], spec.2.2 fun inside => le (show (alloc.vec.Vec.len s.messages).val ≤ i.val by omega)⟩

theorem enumeration (h : Indexed s) (id : Str) : ∃ r, s.enumeration id = .ok r ∧ Scan.Lookup (fun e => e.name = id) s.enums.val r := by
  have shape : declared s = (spellings (·.name) s.messages.val ++ spellings (·.name) s.services.val) ++ spellings (·.name) s.enums.val ++ [] := by
    simp [declared]
  obtain ⟨r, run, spec⟩ := search (after := []) (shape ▸ h.symbols) id
  have nd := (List.nodup_append.mp h.symbols.distinct).2.1
  have few : s.messages.val.length + s.services.val.length < UScalarTy.Usize.size := by
    have e : (spelled s.symbols).length = s.symbols.keys.val.length := List.length_map ..
    have := s.symbols.keys.bound
    rw [h.symbols.2] at e
    simp [declared] at e; omega
  obtain ⟨first, sum, fv⟩ : ∃ n : Std.Usize, (alloc.vec.Vec.len s.messages + alloc.vec.Vec.len s.services : Result Std.Usize) = .ok n ∧
      n.val = s.messages.val.length + s.services.val.length := ⟨_, UScalar.add_of_lt (alloc.vec.Vec.len s.messages) (alloc.vec.Vec.len s.services) (by simpa using few), by simp⟩
  unfold schema.Schema.enumeration
  dsimp only
  rw [sum, bind_ok, show core.str.Str.as_bytes id = .ok id.bytes from rfl, bind_ok, run, bind_ok]
  cases r with
  | none => exact ⟨none, rfl, spec⟩
  | some i =>
    simp only [List.length_append, List.length_map, List.length_nil, Nat.add_zero] at spec
    by_cases le : first ≤ i
    · have le' : first.val ≤ i.val := le
      obtain ⟨d, sub, dv⟩ : ∃ d : Std.Usize, (i - first : Result Std.Usize) = .ok d ∧ d.val = i.val - first.val :=
        ⟨_, UScalar.sub_of_le _ _ le', rfl⟩
      obtain ⟨e, at_, name⟩ := spec.2.1 (by omega) spec.1
      rw [← fv, ← dv] at at_
      refine ⟨some e, ?_, At.first nd at_ name⟩
      dsimp only
      rw [ite_eq_left le, sub, bind_ok]
      exact congrArg (· >>= fun x => Result.ok (some x)) (taken at_)
    · exact ⟨none, by simp [le], spec.2.2 fun inside => le (show first.val ≤ i.val by omega)⟩

theorem message (h : Indexed s) (id : Str) : ∃ r, s.message id = .ok r ∧ Scan.Lookup (fun m => m.name = id) s.messages.val r := by
  obtain ⟨r, run, spec⟩ := message_index h id
  unfold schema.Schema.message
  rw [run, bind_ok]
  cases r with
  | none => exact ⟨none, rfl, spec⟩
  | some i =>
    obtain ⟨m, at_, name⟩ := spec
    refine ⟨some m, ?_, At.first (List.nodup_append.mp (List.nodup_append.mp h.symbols.distinct).1).1 at_ name⟩
    dsimp only
    exact congrArg (· >>= fun x => Result.ok (some x)) (taken at_)

theorem service (h : Indexed s) (id : Str) : ∃ r, s.service id = .ok r ∧ Scan.Lookup (fun v => v.name = id) s.services.val r := by
  obtain ⟨r, run, spec⟩ := service_index h id
  unfold schema.Schema.service
  rw [run, bind_ok]
  cases r with
  | none => exact ⟨none, rfl, spec⟩
  | some i =>
    obtain ⟨m, at_, name⟩ := spec
    refine ⟨some m, ?_, At.first (List.nodup_append.mp (List.nodup_append.mp h.symbols.distinct).1).2.1 at_ name⟩
    dsimp only
    exact congrArg (· >>= fun x => Result.ok (some x)) (taken at_)

end AuthzProof.NameTables
