module
public import AuthzProof.CanonicalWrites
public import AuthzProof.CanonicalSize
public import AuthzProof.Digest

/-! §3.7. The descriptor version is the SHA-256 digest of the catalog's
    spelling, in lowercase hexadecimal between double quotes.

    The writer follows each type that a request can hold until it has written
    them all. A type is reached once, so the schema pays for its definition
    once, and the walk ends. -/

@[expose] public section
open Aeneas.Bounded authz
open descriptor.schema (table.Table)
namespace AuthzProof.Canonical
open NameTables (Named Numbers)
open core.slice.iter (Iter)

/-! ## The walk over types -/

private theorem most_small : 2 * most < UScalarTy.Usize.size := by decide

/-- What holds of the walk after `i` types: `out` and the types still to write fit in the budget and what the schema has paid. -/
private structure Paid (s : descriptor.schema.Schema) (budget : Nat) (out : Bytes) (b : Book) (i : Nat) : Prop where
  within : out.length + weight (b.types.drop i) ≤ budget + ((b.types.take i).map (paid s)).sum
  inside : i ≤ b.types.length

private theorem taken_sum {s : descriptor.schema.Schema} {b : Book} {i : Nat} {n} (here : b.types[i]? = some n) :
    ((b.types.take (i + 1)).map (paid s)).sum = ((b.types.take i).map (paid s)).sum + paid s n := by
  rw [List.take_add_one, here, Option.toList_some, List.map_append, List.sum_append_nat]; simp

private theorem dropped {b : Book} {i : Nat} {n} (here : b.types[i]? = some n) : weight (b.types.drop i) = 64 + n.length + weight (b.types.drop (i + 1)) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp here
  rw [List.drop_eq_getElem_cons lt]; simp only [weight, List.map_cons, List.sum_cons]

private theorem marked (n : Bytes) (d : Definition) (b : Book) : 0 < (definition n d b).1.length := by
  cases d <;> simp only [definition, Canonical.seq, number, List.length_append] <;>
    exact Nat.lt_of_lt_of_le (List.length_pos_iff.mpr (ContextProto.varint_some _)) (Nat.le_add_right ..)

private theorem walk {s : descriptor.schema.Schema} (indexed : NameTables.Indexed s) {budget : Nat} (room : budget + 1024 * Etag.StorageCost.types s < most) :
    ∀ (left : Nat) (c : State) (out : Bytes) (b : Book) (i : Std.Usize), Holds c out b → Paid s budget out b i.val → most ≤ out.length + left →
      ∃ (steps : Nat) (c' : State) (x : Bytes) (b' : Book), Runs (fun z : State × Std.Usize => server.etag.Canonical.impl.types_loop0.body s z.1 z.2) (c, i) steps
          (.ok (c'.bytes, c'.texts, c'.reached, c'.types)) ∧ steps + out.length ≤ most + 1 ∧
        Follows (define s) i.val b x b' ∧ Holds c' (out ++ x) b' ∧ (out ++ x).length ≤ budget + 1024 * Etag.StorageCost.types s := by
  intro left
  induction left with
  | zero =>
    intro c out b i h p short
    have once := paid_once s (List.Nodup.sublist (List.take_sublist i.val b.types) h.reached.distinct)
    have := p.within; omega
  | succ left ih =>
    intro c out b i h p short
    have once := paid_once s (List.Nodup.sublist (List.take_sublist i.val b.types) h.reached.distinct)
    have within := p.within
    have count : c.types.len.val = b.types.length := by rw [alloc.vec.Vec.len_val, ← h.types, List.length_map]
    by_cases more : i.val < b.types.length
    · obtain ⟨n, here⟩ : ∃ n, b.types[i.val]? = some n := ⟨_, List.getElem?_eq_getElem more⟩
      obtain ⟨t, at_, spelled⟩ : ∃ t, c.types.val[i.val]? = some t ∧ t.bytes.val = n := by
        rw [← h.types, List.getElem?_map, Option.map_eq_some_iff] at here; exact here
      have once' := paid_once s (List.Nodup.sublist (List.take_sublist (i.val + 1) b.types) h.reached.distinct)
      rw [taken_sum here] at once'
      rw [dropped here] at within
      have few := h.few
      have cost := costs_definition s n b (Nat.le_trans (by omega : _ ≤ most) (by decide))
      have whole : weight b.types = weight (b.types.take (i.val + 1)) + weight (b.types.drop (i.val + 1)) := by rw [← weight_append, List.take_append_drop]
      obtain ⟨tail, ends⟩ := (grows_definition n (define s n) b).2
      have all : weight (definition n (define s n) b).2.types = weight b.types + weight tail := by rw [← ends, weight_append]
      have small := cost.1
      rw [all] at small
      have grown : (out ++ (definition n (define s n) b).1).length < most := by rw [List.length_append]; omega
      obtain ⟨d, run, hd⟩ := writes_definition indexed t c out b h (spelled ▸ grown)
      rw [spelled] at hd
      have go : i < c.types.len := by change i.val < c.types.len.val; omega
      have fits := h.fewer
      let j : Std.Usize := ⟨i.val + 1, by have := most_small; omega⟩
      have inc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := UScalar.add_eq_ok_iff.mpr rfl
      have step : server.etag.Canonical.impl.types_loop0.body s c i = .ok (.cont (d, j)) := by
        simp only [server.etag.Canonical.impl.types_loop0.body, go, ite_true, NameTables.taken at_, textClone, bind_ok, run, inc]
      have low : (definition n (define s n) b).2.types.take (i.val + 1) = b.types.take (i.val + 1) := by
        rw [← ends, List.take_append_of_le_length more]
      have high : weight ((definition n (define s n) b).2.types.drop (i.val + 1)) = weight (b.types.drop (i.val + 1)) + weight tail := by
        rw [← ends, List.drop_append_of_le_length more, weight_append]
      have pos := marked n (define s n) b
      have next : Paid s budget (out ++ (definition n (define s n) b).1) (definition n (define s n) b).2 j.val := by
        refine ⟨?_, by rw [← ends, List.length_append]; exact Nat.le_trans more (Nat.le_add_right ..)⟩
        change _ + weight (List.drop (i.val + 1) _) ≤ _ + ((List.take (i.val + 1) _).map (paid s)).sum
        rw [low, high, taken_sum here, List.length_append]
        omega
      obtain ⟨steps, c', x, b', runs, bound, follows, holds, size⟩ := ih d _ _ j hd next (by rw [List.length_append]; omega)
      rw [List.length_append] at bound
      refine ⟨steps + 1, c', _, b', .cont step runs, by omega, .more here follows, ?_, ?_⟩
      · rw [← List.append_assoc]; exact holds
      · rw [← List.append_assoc]; exact size
    · have stop : ¬ i < c.types.len := by change ¬ i.val < c.types.len.val; omega
      refine ⟨1, c, [], b, .done (by simp only [server.etag.Canonical.impl.types_loop0.body, stop, ite_false]), by omega, .done (by omega), by rwa [List.append_nil], ?_⟩
      rw [List.append_nil]; omega

/-! ## The ending -/

private theorem in_range (n k : Nat) (le : n ≤ k) : ((List.range k).filter fun i => decide (i < n)) = List.range n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  induction d with
  | zero => exact List.filter_eq_self.mpr fun i m => by simpa using m
  | succ d ih => rw [← Nat.add_assoc, List.range_succ, List.filter_append, ih (Nat.le_add_right ..)]; simp

/-- The positions of the messages, in byte order of their names. -/
theorem message_order {s : descriptor.schema.Schema} (indexed : NameTables.Indexed s) :
    ∃ order, descriptor.schema.Schema.messages_by_name s = .ok order ∧ (∀ i ∈ order.val, i.val < s.messages.val.length) ∧
      Ordered (·.name.bytes.val) s.messages.val (picked s.messages.val order.val) := by
  obtain ⟨all, sort, perm, sorted⟩ := AuthzProof.Table.sorted_exact indexed.symbols.1
  rw [indexed.symbols.2] at perm sorted
  have total : (NameTables.declared s).length = s.messages.val.length + (s.services.val.length + s.enums.val.length) := by simp [NameTables.declared]
  let keep (i : Std.Usize) : Bool := decide (i.val < s.messages.val.length)
  have len : (alloc.vec.Vec.len s.messages).val = s.messages.val.length := alloc.vec.Vec.len_val _
  have run : ∀ (is : List Std.Usize) (done_ : alloc.vec.Vec Std.Usize), done_.val.length + is.length < UScalarTy.Usize.size →
      ∃ out, Runs (fun z : Iter Std.Usize × alloc.vec.Vec Std.Usize => descriptor.schema.Schema.messages_by_name_loop.body s.messages z.1 z.2) (⟨is⟩, done_) (is.length + 1) (.ok out) ∧
        out.val = done_.val ++ is.filter keep := by
    intro is
    induction is with
    | nil => exact fun done_ _ => ⟨done_, .done rfl, by simp⟩
    | cons i is ih =>
      intro done_ room
      simp only [List.length_cons] at room
      by_cases yes : i.val < s.messages.val.length
      · have lt : i < alloc.vec.Vec.len s.messages := by change i.val < (alloc.vec.Vec.len s.messages).val; omega
        obtain ⟨more, push, eq⟩ : ∃ more, alloc.vec.Vec.push done_ i = .ok more ∧ more.val = done_.val ++ [i] := ⟨_, alloc.vec.Vec.push_of_lt done_ i (by omega), rfl⟩
        obtain ⟨out, runs, spec⟩ := ih more (by rw [eq, List.length_append, List.length_singleton]; omega)
        refine ⟨out, .cont (by simp only [descriptor.schema.Schema.messages_by_name_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, lt, ite_true, push]) runs, ?_⟩
        rw [spec, eq, List.filter_cons_of_pos (by simpa [keep] using yes)]; simp
      · have nlt : ¬ i < alloc.vec.Vec.len s.messages := by change ¬ i.val < (alloc.vec.Vec.len s.messages).val; omega
        obtain ⟨out, runs, spec⟩ := ih done_ (by omega)
        refine ⟨out, .cont (by simp only [descriptor.schema.Schema.messages_by_name_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, nlt, ite_false]) runs, ?_⟩
        rw [spec, List.filter_cons_of_neg (by simpa [keep] using yes)]
  obtain ⟨order, runs, spec⟩ := run all.val (alloc.vec.Vec.new _) (by simpa using all.bound)
  have spec : order.val = all.val.filter keep := by simpa using spec
  have inside : ∀ i ∈ order.val, i.val < s.messages.val.length := fun i m => by
    rw [spec] at m; simpa [keep] using (List.mem_filter.mp m).2
  refine ⟨order, ?_, inside, ?_, ?_⟩
  · simp only [descriptor.schema.Schema.messages_by_name, sort, bind_ok, core.slice.iter.iter_eq_ok]
    exact runs.iterate_eq (Nat.le_refl _)
  · have low : (order.val.map UScalar.val).Perm (List.range s.messages.val.length) := by
      have := perm.filter fun i => decide (i < s.messages.val.length)
      rw [in_range _ _ (by omega), List.filter_map] at this
      rw [spec]; exact this
    have := low.filterMap (fun i => s.messages.val[i]?)
    rwa [all_picked, List.filterMap_map] at this
  · rw [picked_names _ _ _ inside]
    have part := sorted.sublist (List.Sublist.map (fun i : Std.Usize => AuthzProof.Table.named (NameTables.declared s) i.val) (List.filter_sublist (p := keep)))
    rw [← spec] at part
    have same : (order.val.map fun i => AuthzProof.Table.named (s.messages.val.map (·.name.bytes.val)) i.val) = order.val.map fun i => AuthzProof.Table.named (NameTables.declared s) i.val := by
      refine List.map_congr_left fun i m => ?_
      have lt := inside i m
      simp [AuthzProof.Table.named, NameTables.declared, List.getElem?_append_left, lt]
    rw [same]; exact part

private theorem any_find {t : table.Table} {ks} (h : Numbers t ks) (k : Slice Std.U8) (eq : k.val = any) :
    ∃ o, table.Table.find t k = .ok o ∧ core.option.Option.is_some o = decide (any ∈ ks) := by
  obtain ⟨r, run, found, missing⟩ := AuthzProof.Table.find_total h.1 k
  rw [h.2, eq] at found missing
  refine ⟨r, run, ?_⟩
  cases r with
  | none => simpa [core.option.Option.is_some] using missing rfl
  | some i => simpa [core.option.Option.is_some] using List.mem_of_getElem? (found i rfl)

private abbrev any_text : Slice Std.U8 := Array.to_slice (Array.make (⟨19, by decide⟩ : Std.Usize) [⟨103, by decide⟩, ⟨111, by decide⟩, ⟨111, by decide⟩, ⟨103, by decide⟩,
  ⟨108, by decide⟩, ⟨101, by decide⟩, ⟨46, by decide⟩, ⟨112, by decide⟩, ⟨114, by decide⟩, ⟨111, by decide⟩, ⟨116, by decide⟩, ⟨111, by decide⟩, ⟨98, by decide⟩, ⟨117, by decide⟩,
  ⟨102, by decide⟩, ⟨46, by decide⟩, ⟨65, by decide⟩, ⟨110, by decide⟩, ⟨121, by decide⟩])

/-- What the writer does after its walk. -/
private def finish (s : descriptor.schema.Schema) (c : State) : Result State := do
  let d ← server.etag.Canonical.number c ⟨0, by decide⟩
  let o ← table.Table.find d.reached any_text
  if core.option.Option.is_some o then do
    let order ← descriptor.schema.Schema.messages_by_name s
    let d ← server.etag.Canonical.number d order.len
    server.etag.Canonical.impl.types_loop1 ⟨order.val⟩ d s
  else .ok d

private theorem types_eq (s : descriptor.schema.Schema) (c c' : State)
    (h : server.etag.Canonical.impl.types_loop0 c s ⟨0, by decide⟩ = .ok (c'.bytes, c'.texts, c'.reached, c'.types)) : server.etag.Canonical.impl.types c s = finish s c' := by
  simp only [server.etag.Canonical.impl.types, h, bind_ok]
  rfl

private theorem writes_finish {s : descriptor.schema.Schema} (indexed : NameTables.Indexed s) : ∃ names, Ordered id (messages s) names ∧ Writes (finish s) (ending names) := by
  obtain ⟨order, by_name, inside, ordered⟩ := message_order indexed
  let name_of (m : descriptor.schema.Message) : Bytes := m.name.bytes.val
  refine ⟨(picked s.messages.val order.val).map name_of, ordered.map (f := name_of) (key := id), fun c out b h room => ?_⟩
  have size : (picked s.messages.val order.val).length = order.val.length := by
    simpa only [List.length_map] using congrArg List.length (picked_names name_of s.messages.val order.val inside)
  have one (i : Std.Usize) (lt : i.val < s.messages.val.length) (is : List Std.Usize) (c : State) : server.etag.Canonical.impl.types_loop1.body s ⟨i :: is⟩ c =
      (do let d ← server.etag.Canonical.name c s.messages.val[i.val].name; Result.ok (ControlFlow.cont (⟨is⟩, d))) := by
    simp only [server.etag.Canonical.impl.types_loop1.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, NameTables.taken (List.getElem?_eq_getElem lt)]
  have list : Writes (fun c' => do let d ← server.etag.Canonical.number c' order.len; server.etag.Canonical.impl.types_loop1 ⟨order.val⟩ d s) (many name ((picked s.messages.val order.val).map name_of)) := by
    rw [many_map]
    have := (writes_number order.len).seq (Writes.picked (body := server.etag.Canonical.impl.types_loop1.body s) (s := fun m => name (name_of m)) (fun _ => rfl) one order.val inside
      fun m _ => writes_title m.name)
    rw [alloc.vec.Vec.len_val, ← size] at this
    exact this
  by_cases yes : any ∈ b.types
  · have same : ending ((picked s.messages.val order.val).map name_of) b = (number 0 ≫ many name ((picked s.messages.val order.val).map name_of)) b := by simp only [ending, yes, ite_true]
    rw [same] at room ⊢
    simp only [Canonical.seq, ← List.append_assoc] at room ⊢
    obtain ⟨d, run, hd⟩ := writes_number ⟨0, by decide⟩ c out b h (by simp only [List.length_append] at room ⊢; omega)
    have run : server.etag.Canonical.number c ⟨0, by decide⟩ = .ok d := run
    have hd' : Numbers d.reached b.types := hd.reached
    obtain ⟨o, find, known⟩ := any_find hd' any_text rfl
    obtain ⟨e, run', he⟩ := list d _ _ hd room
    refine ⟨e, ?_, he⟩
    rw [finish, run, bind_ok, find, bind_ok, known, decide_eq_true yes, ite_eq_left rfl, by_name, bind_ok]
    exact run'
  · have same : ending ((picked s.messages.val order.val).map name_of) b = number 0 b := by simp [ending, yes, Canonical.seq, skip, number]
    rw [same] at room ⊢
    obtain ⟨d, run, hd⟩ := writes_number ⟨0, by decide⟩ c out b h room
    have run : server.etag.Canonical.number c ⟨0, by decide⟩ = .ok d := run
    have hd' : Numbers d.reached b.types := hd.reached
    obtain ⟨o, find, known⟩ := any_find hd' any_text rfl
    refine ⟨d, ?_, hd⟩
    rw [finish, run, bind_ok, find, bind_ok, known, decide_eq_false yes, ite_eq_right Bool.false_ne_true]

/-! ## Whole catalogs -/

/-- What the version of a catalog rests on. The interpreter establishes all but the last part, which is a fact about memory. -/
structure Spellable (c : descriptor.Catalog) : Prop where
  indexed : NameTables.Indexed c.schema
  resources : Named (·.resource_type) c.resources.val
  methods : Named (·.rpc) c.methods.val
  rooms : ∀ m ∈ c.methods.val, ∀ x, m.writer = some x → Rooms x.shape.messages.val
  live : Etag.StorageCost.live c ≤ Storage.userEnd

private theorem nothing_yet : ∃ c, server.etag.Canonical.new = .ok c ∧ Holds c [] ⟨[], []⟩ := by
  obtain ⟨t, new, num⟩ := NameTables.nothing
  exact ⟨⟨alloc.vec.Vec.new _, t, t, alloc.vec.Vec.new _⟩, by simp only [server.etag.Canonical.new, new, bind_ok], rfl, num, num, rfl, Nat.le_refl _, Nat.le_refl _, nofun⟩

/-- The most that a catalog's spelling can hold before the walk over its types. -/
private def before (c : descriptor.Catalog) : Nat := 50 + 1024 * (Etag.StorageCost.optional Etag.StorageCost.text c.service +
  Etag.StorageCost.items Etag.StorageCost.resource c.resources.val + Etag.StorageCost.items Etag.StorageCost.method c.methods.val)

private theorem budgets {c : descriptor.Catalog} (live : Etag.StorageCost.live c ≤ Storage.userEnd) :
    before c + 1024 * Etag.StorageCost.types c.schema + (20 + 1024 * Etag.StorageCost.types c.schema) < most := by
  have limit : 4096 * Storage.userEnd + 4096 < most := by decide
  unfold Etag.StorageCost.live at live
  unfold before; omega

private theorem flat {β : Type} {f g h : State → Result State} {c d : State} (k : State → Result β) (run : (do let a ← f c; let a ← g a; h a) = Result.ok d) :
    (do let a ← f c; let a ← g a; let a ← h a; k a) = k d := by
  have := congrArg (fun r => r >>= k) run
  simpa only [bind_assoc, bind_ok] using this

/-- The writer spells the catalog. -/
theorem written {c : descriptor.Catalog} (h : Spellable c) : ∃ out : alloc.vec.Vec Std.U8, Canonical c out.val ∧ out.val.length < most ∧
    server.etag.descriptor_etag c = server.digest.quoted out := by
  have indexed := h.indexed
  have enough := budgets h.live
  have fits : most < 2 ^ 64 := by decide
  obtain ⟨rs, hr, wr⟩ := writes_resources c.resources.deref h.resources
  obtain ⟨ms, hm, wm⟩ := writes_methods c.methods.deref h.methods h.rooms
  obtain ⟨names, hn, wn⟩ := writes_finish indexed
  obtain ⟨c0, new, h0⟩ := nothing_yet
  have cost := costs_interpretation (c := c) hr hm ⟨[], []⟩ (by change 0 + before c ≤ _; omega)
  change _ + _ ≤ before c + 0 ∧ _ ≤ 0 + before c at cost
  have first : Writes _ (interpretation c.service rs ms) := (writes_option c.service).seq (wr.seq wm)
  generalize eq : interpretation c.service rs ms = script at cost first
  obtain ⟨c1, run1, h1⟩ := first c0 [] _ h0 (by rw [List.nil_append]; omega)
  rw [List.nil_append] at h1
  obtain ⟨steps, c2, x, b, runs, bound, follows, h2, size⟩ := walk indexed (budget := before c) (by omega) most c1 _ _ ⟨0, by decide⟩ h1
    ⟨by simp only [List.drop_zero, List.take_zero, List.map_nil, List.sum_nil]; omega, Nat.zero_le _⟩ (by omega)
  have few := h2.few
  have tail := costs_ending hn b (by omega)
  obtain ⟨c3, run3, h3⟩ := wn c2 _ b h2 (by rw [List.length_append]; omega)
  have loop0 : server.etag.Canonical.impl.types_loop0 c1 c.schema ⟨0, by decide⟩ = .ok (c2.bytes, c2.texts, c2.reached, c2.types) :=
    runs.iterate_eq (by change _ ≤ UScalarTy.Usize.size - 0; have := most_small; omega)
  have total : ((script ⟨[], []⟩).1 ++ x ++ (ending names b).1).length < most := by rw [List.length_append]; omega
  refine ⟨c3.bytes, ?_, by rw [h3.bytes]; exact total, ?_⟩
  · rw [h3.bytes, List.append_assoc]
    exact ⟨rs, ms, names, x, b, hr, hm, hn, eq ▸ follows, by rw [eq]⟩
  · simp only [server.etag.descriptor_etag, new, bind_ok]
    refine (flat (f := fun a => server.etag.Canonical.option a c.service) (g := fun a => server.etag.Canonical.resources a c.resources.deref)
      (h := fun a => server.etag.Canonical.methods a c.methods.deref) (fun a => do let d ← server.etag.Canonical.impl.types a c.schema; server.digest.quoted d.bytes.deref) run1).trans ?_
    simp only [types_eq _ _ _ loop0, run3, bind_ok]
    rfl

/-- §3.7. The descriptor version is the SHA-256 digest of the catalog's spelling, in quotes. -/
theorem etag_exact {c : descriptor.Catalog} (h : Spellable c) : ∃ out tag, Canonical c out ∧ server.etag.descriptor_etag c = .ok tag ∧
    Sha256.nats tag.bytes.val = Sha256.quoted (Sha256.nats out) := by
  obtain ⟨out, spells, short, same⟩ := written h
  obtain ⟨tag, run, digest⟩ := Sha256.exact out (by have : 8 * most < 18446744073709551616 := by decide
                                                    omega)
  exact ⟨out.val, tag, spells, same.trans run, digest⟩

end AuthzProof.Canonical

#print axioms AuthzProof.Canonical.etag_exact
