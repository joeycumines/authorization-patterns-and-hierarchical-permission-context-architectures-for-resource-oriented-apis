module
public import AuthzProof.Prefix
public import AuthzProof.Lookup

/-! The writable shape of a resource lists each schema message at most once.

    This is what bounds the guards of a catalog by its descriptor bytes.
    `field_guards.shape` walks message types breadth first, and a type enters
    the walk only if it is not there already. Its size is therefore at most
    that of the schema, however many field paths reach a type and however
    recursive the types are. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.ShapeBound

/-- A property of the loop state that every step keeps decides the result. -/
theorem loop_invariant {α β : Type} [LoopBound α]
    {body : α → Result (ControlFlow α β)} (I : α → Prop) (Q : β → Prop)
    (step : ∀ x y, I x → body x = .ok (.cont y) → I y)
    (last : ∀ x r, I x → body x = .ok (.done r) → Q r)
    {x : α} {r : β} (start : I x) (h : loop body x = .ok r) : Q r := by
  obtain ⟨n, bound, run⟩ := iterate_sound
    (show iterate body (LoopBound.steps x) x = .ok r from h) (by intro e; cases e)
  clear h bound
  generalize hr : (Result.ok r : Result β) = res at run
  induction run with
  | done hb => cases hr; exact last _ _ start hb
  | fail hb => cases hr
  | cont hb _ ih => exact ih (step _ _ start hb) hr

theorem bind_ok_iff {α β : Type} {x : Result α} {f : α → Result β} {y : β} :
    (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | ok a =>
    constructor
    · exact fun h => ⟨a, rfl, h⟩
    · rintro ⟨b, hb, h⟩; cases hb; exact h
  | fail e =>
    constructor
    · intro h; cases h
    · rintro ⟨b, hb, _⟩; cases hb
  | exhausted =>
    constructor
    · intro h; cases h
    · rintro ⟨b, hb, _⟩; cases hb

theorem index_eq {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_usize_eq,alloc.vec.Vec.deref_eq,Slice.index_usize_of_lt v i h]

theorem below {v : alloc.vec.Vec α} {i : Std.Usize} :
    i < v.len ↔ i.val < v.val.length := by
  change i.val < v.len.val ↔ _
  rw [alloc.vec.Vec.len_val]

/-- Distinct members of a list weigh no more than the list. -/
theorem sum_le_of_nodup_subset {α : Type} (f : α → Nat) :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) →
      (xs.map f).sum ≤ (ys.map f).sum
  | [], _, _, _ => by simp
  | x :: xs, ys, distinct, sub => by
    obtain ⟨a, b, rfl⟩ := List.append_of_mem (sub x List.mem_cons_self)
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    have ih := sum_le_of_nodup_subset f xs (a ++ b) rest (by
      intro y hy
      rcases List.mem_append.mp (sub y (List.mem_cons_of_mem _ hy)) with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (h ▸ hy) fresh
        · exact List.mem_append_right _ h)
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at ih ⊢
    omega

theorem sum_ones {α : Type} : ∀ xs : List α, (xs.map (fun _ => 1)).sum = xs.length
  | [] => rfl
  | _ :: xs => by
    rw [List.map_cons, List.sum_cons, sum_ones xs, List.length_cons, Nat.add_comm]

/-- `names'` extends `names`, and stays free of duplicates. -/
def Grows (names names' : alloc.vec.Vec Str) : Prop :=
  (∃ ext, names'.val = names.val ++ ext) ∧ (names.val.Nodup → names'.val.Nodup)

theorem Grows.refl (names : alloc.vec.Vec Str) : Grows names names :=
  ⟨⟨[], by simp⟩, id⟩

theorem Grows.trans {a b c : alloc.vec.Vec Str} (h : Grows a b) (k : Grows b c) :
    Grows a c := by
  obtain ⟨⟨x, hx⟩, hn⟩ := h
  obtain ⟨⟨y, hy⟩, kn⟩ := k
  exact ⟨⟨x ++ y, by rw [hy, hx, List.append_assoc]⟩, kn ∘ hn⟩

theorem message_found {schema : descriptor.schema.Schema} {target : Str}
    {m : descriptor.schema.Message}
    (h : descriptor.schema.Schema.message schema target = .ok (some m)) :
    m ∈ schema.messages.val ∧ m.name = target := by
  have all : ∀ r, descriptor.schema.Schema.message_loop ⟨schema.messages.val⟩ target = .ok r →
      ∀ m, r = some m → m ∈ schema.messages.val ∧ m.name = target := by
    intro r hr
    refine loop_invariant
      (I := fun it => ∀ x ∈ it.remaining, x ∈ schema.messages.val)
      (Q := fun r => ∀ m, r = some m → m ∈ schema.messages.val ∧ m.name = target)
      ?_ ?_ (fun x hx => hx) hr
    · rintro ⟨xs⟩ y inside hb
      cases xs with
      | nil => simp [descriptor.schema.Schema.message_loop.body] at hb
      | cons x xs =>
        simp only [descriptor.schema.Schema.message_loop.body,
          core.slice.iter.IteratorSliceIter.next_cons, bind_ok, Lookup.equal] at hb
        split at hb
        · cases hb
        · cases hb
          exact fun z hz => inside z (List.mem_cons_of_mem _ hz)
    · rintro ⟨xs⟩ r inside hb m rfl
      cases xs with
      | nil => simp [descriptor.schema.Schema.message_loop.body] at hb
      | cons x xs =>
        simp only [descriptor.schema.Schema.message_loop.body,
          core.slice.iter.IteratorSliceIter.next_cons, bind_ok, Lookup.equal] at hb
        split at hb
        · rename_i same
          cases hb
          exact ⟨inside _ List.mem_cons_self, of_decide_eq_true same⟩
        · cases hb
  exact all _ h m rfl

theorem intern_grows {names names' : alloc.vec.Vec Str} {n : Str}
    {i : Std.Usize} (h : descriptor.field_guards.intern names n = .ok (i, names')) :
    Grows names names' := by
  have all : Grows names (i, names').2 := by
    refine loop_invariant
      (I := fun (i : Std.Usize) =>
        ∀ k (hk : k < names.val.length), k < i.val → names.val[k] ≠ n)
      (Q := fun (r : Std.Usize × alloc.vec.Vec Str) => Grows names r.2)
      ?_ ?_ (fun k _ hk => absurd hk (Nat.not_lt_zero k)) h
    · intro i j seen hb
      unfold descriptor.field_guards.intern_loop.body at hb
      simp only at hb
      split at hb
      · rename_i hlt
        have hi : i.val < names.val.length := below.mp hlt
        simp only [index_eq _ _ hi, bind_ok,
          Lookup.equal] at hb
        split at hb
        · cases hb
        · rename_i different
          obtain ⟨next, hnext, hb⟩ := bind_ok_iff.mp hb
          cases hb
          have hval := UScalar.add_eq_ok_iff.mp hnext
          intro k hk hkj
          have : k < i.val ∨ k = i.val := by
            change j.val = i.val + 1 at hval
            omega
          rcases this with before | rfl
          · exact seen k hk before
          · exact fun same => different (decide_eq_true same)
      · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
        obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
        cases hb
    · intro i r seen hb
      unfold descriptor.field_guards.intern_loop.body at hb
      simp only at hb
      split at hb
      · rename_i hlt
        have hi : i.val < names.val.length := below.mp hlt
        simp only [index_eq _ _ hi, bind_ok,
          Lookup.equal] at hb
        split at hb
        · cases hb; exact Grows.refl names
        · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          cases hb
      · rename_i hge
        have hi : ¬ i.val < names.val.length := mt below.mpr hge
        rw [textClone] at hb
        simp only [bind_ok] at hb
        obtain ⟨out, hpush, hb⟩ := bind_ok_iff.mp hb
        cases hb
        have hout := alloc.vec.Vec.push_eq_ok_iff.mp hpush
        have fresh : n ∉ names.val := by
          intro mem
          obtain ⟨k, hk, same⟩ := List.getElem_of_mem mem
          exact seen k hk (by omega) same
        refine ⟨⟨[n], hout⟩, fun distinct => ?_⟩
        change out.val.Nodup
        rw [hout, List.nodup_append]
        refine ⟨distinct, by simp, ?_⟩
        intro a ha b hb same
        have : b = n := by simpa using hb
        exact fresh (this ▸ same ▸ ha)
  exact all

/-- A field that leads to no message leaves the walk as it is. -/
theorem leaf_grows {names : alloc.vec.Vec Str}
    {p : alloc.vec.Vec Str × Option Std.Usize}
    (h : Result.ok (names, (none : Option Std.Usize)) = .ok p) : Grows names p.1 := by
  cases h; exact Grows.refl names

/-- Following a written field adds at most its message type to the walk. -/
theorem child_grows {n : Str} {names : alloc.vec.Vec Str}
    {w : Std.Usize × alloc.vec.Vec Str} {p : alloc.vec.Vec Str × Option Std.Usize}
    (hi : descriptor.field_guards.intern names n = .ok w)
    (h : Result.ok (w.2, some w.1) = .ok p) : Grows names p.1 := by
  cases h
  exact intern_grows (i := w.1) hi

theorem member_grows {schema : descriptor.schema.Schema} {resource : descriptor.Resource}
    {message : descriptor.schema.Message} {column : descriptor.schema.Column}
    {names names' : alloc.vec.Vec Str}
    {r : core.result.Result descriptor.WriteField descriptor.RegistrationError}
    (h : descriptor.field_guards.member schema resource message column names =
      .ok (r, names')) : Grows names names' := by
  unfold descriptor.field_guards.member at h
  repeat' first
    | (obtain ⟨_, _, h⟩ := bind_ok_iff.mp h)
    | split at h
  all_goals cases h
  all_goals first
    | exact Grows.refl names
    | (apply leaf_grows; assumption)
    | (apply child_grows <;> assumption)

/-- One message contributes one member for each of its fields. -/
theorem members_exact {schema : descriptor.schema.Schema} {resource : descriptor.Resource}
    {message : descriptor.schema.Message} {names names' : alloc.vec.Vec Str}
    {r : core.result.Result (alloc.vec.Vec descriptor.WriteField) descriptor.RegistrationError}
    (h : descriptor.field_guards.members schema resource message names = .ok (r, names')) :
    Grows names names' ∧
      ∀ ms, r = .Ok ms → ms.val.length = message.fields.val.length := by
  unfold descriptor.field_guards.members descriptor.field_guards.members_loop at h
  simp only [core.slice.Slice.iter, bind_ok] at h
  have all : Grows names (r, names').2 ∧
      ∀ ms, (r, names').1 = .Ok ms → ms.val.length = message.fields.val.length := by
    refine loop_invariant
      (body := fun (iter, names, out) => descriptor.field_guards.members_loop.body schema
        resource message.file message.name message.fields message.map_entry message.options
        iter names out)
      (I := fun (s : core.slice.iter.Iter descriptor.schema.Column ×
          alloc.vec.Vec Str × alloc.vec.Vec descriptor.WriteField) =>
        Grows names s.2.1 ∧
          s.2.2.val.length + s.1.remaining.length = message.fields.val.length)
      (Q := fun (r : core.result.Result (alloc.vec.Vec descriptor.WriteField)
          descriptor.RegistrationError × alloc.vec.Vec Str) =>
        Grows names r.2 ∧ ∀ ms, r.1 = .Ok ms → ms.val.length = message.fields.val.length)
      ?_ ?_ (x := (⟨message.fields.val⟩, names, alloc.vec.Vec.new descriptor.WriteField))
      ⟨Grows.refl names, by simp [alloc.vec.Vec.new]⟩ h
    · rintro ⟨⟨xs⟩, seen, out⟩ ⟨⟨ys⟩, seen', out'⟩ ⟨grown, count⟩ hb
      unfold descriptor.field_guards.members_loop.body at hb
      cases xs with
      | nil => simp at hb
      | cons x xs =>
        simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
        obtain ⟨⟨one, names1⟩, hm, hb⟩ := bind_ok_iff.mp hb
        have step := member_grows hm
        simp only at hb
        obtain ⟨flow, _, hb⟩ := bind_ok_iff.mp hb
        split at hb
        · obtain ⟨out1, hpush, hb⟩ := bind_ok_iff.mp hb
          cases hb
          have hout := alloc.vec.Vec.push_eq_ok_iff.mp hpush
          refine ⟨grown.trans step, ?_⟩
          change out'.val.length + ys.length = _
          rw [hout, List.length_append]
          simp only [List.length_cons, List.length_nil] at count ⊢
          omega
        · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          cases hb
    · rintro ⟨⟨xs⟩, seen, out⟩ r ⟨grown, count⟩ hb
      unfold descriptor.field_guards.members_loop.body at hb
      cases xs with
      | nil =>
        simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok] at hb
        cases hb
        refine ⟨grown, ?_⟩
        intro ms same
        cases same
        simpa using count
      | cons x xs =>
        simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
        obtain ⟨⟨one, names1⟩, hm, hb⟩ := bind_ok_iff.mp hb
        have step := member_grows hm
        simp only at hb
        obtain ⟨flow, _, hb⟩ := bind_ok_iff.mp hb
        split at hb
        · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          cases hb
        · rename_i residual _
          obtain ⟨failed, hf, hb⟩ := bind_ok_iff.mp hb
          cases hb
          refine ⟨grown.trans step, ?_⟩
          rintro ms rfl
          cases residual with
          | Ok never => cases never
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hf
  exact all

theorem nodup_of_map {α β : Type} {f : α → β} :
    ∀ {xs : List α}, (xs.map f).Nodup → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr
      ⟨fun mem => fresh (List.mem_map_of_mem mem), nodup_of_map rest⟩

/-- From distinct names, the walk reads the members of distinct messages. -/
theorem walk_messages {schema : descriptor.schema.Schema} {resource : descriptor.Resource}
    {names : alloc.vec.Vec Str} {sh : descriptor.Shape} (distinct : names.val.Nodup)
    (h : descriptor.field_guards.shape_loop schema resource.message resource.service
      resource.noun resource.name_field resource.resource_type resource.plural
      resource.patterns (alloc.vec.Vec.new (alloc.vec.Vec descriptor.WriteField)) names
      (⟨0, by decide⟩ : Std.Usize) = .ok (.Ok sh)) :
    ∃ seen : List descriptor.schema.Message, seen.Nodup ∧
      (∀ m ∈ seen, m ∈ schema.messages.val) ∧
      sh.messages.val.map (fun ms => ms.val.length) =
        seen.map (fun m => m.fields.val.length) := by
  unfold descriptor.field_guards.shape_loop at h
  have all : ∀ sh', (core.result.Result.Ok sh :
      core.result.Result descriptor.Shape descriptor.RegistrationError) = .Ok sh' →
      ∃ seen : List descriptor.schema.Message, seen.Nodup ∧
        (∀ m ∈ seen, m ∈ schema.messages.val) ∧
        sh'.messages.val.map (fun ms => ms.val.length) =
          seen.map (fun m => m.fields.val.length) := by
    refine loop_invariant
      (body := fun (out, names, i) => descriptor.field_guards.shape_loop.body schema
        resource.message resource.service resource.noun resource.name_field
        resource.resource_type resource.plural resource.patterns out names i)
      (I := fun (s : alloc.vec.Vec (alloc.vec.Vec descriptor.WriteField) ×
          alloc.vec.Vec Str × Std.Usize) =>
        s.2.1.val.Nodup ∧ ∃ seen : List descriptor.schema.Message,
          seen.map (fun m => m.name) = s.2.1.val.take s.2.2.val ∧
          (∀ m ∈ seen, m ∈ schema.messages.val) ∧
          s.1.val.map (fun ms => ms.val.length) = seen.map (fun m => m.fields.val.length))
      (Q := fun (r : core.result.Result descriptor.Shape descriptor.RegistrationError) =>
        ∀ sh', r = .Ok sh' → ∃ seen : List descriptor.schema.Message, seen.Nodup ∧
          (∀ m ∈ seen, m ∈ schema.messages.val) ∧
          sh'.messages.val.map (fun ms => ms.val.length) =
            seen.map (fun m => m.fields.val.length))
      ?_ ?_ (x := (alloc.vec.Vec.new (alloc.vec.Vec descriptor.WriteField), names,
        (⟨0, by decide⟩ : Std.Usize)))
      ⟨distinct, [], by simp, by simp, by simp [alloc.vec.Vec.new]⟩ h
    · rintro ⟨out, names, at_⟩ ⟨out', names', at'⟩ ⟨distinct, seen, hseen, inside, sizes⟩ hb
      unfold descriptor.field_guards.shape_loop.body at hb
      simp only at hb
      split at hb
      · rename_i hlt
        have hi : at_.val < names.val.length := below.mp hlt
        simp only [index_eq _ _ hi, bind_ok] at hb
        obtain ⟨found, hfound, hb⟩ := bind_ok_iff.mp hb
        split at hb
        · cases hb
        · rename_i m
          obtain ⟨mem, named⟩ := message_found hfound
          obtain ⟨⟨r, names1⟩, hms, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨⟨⟨ext, hext⟩, keeps⟩, count⟩ := members_exact hms
          simp only at hb
          cases r with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok_iff] at hb
          | Ok ms =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨out1, hpush, hb⟩ := bind_ok_iff.mp hb
            obtain ⟨next, hnext, hb⟩ := bind_ok_iff.mp hb
            cases hb
            have hout := alloc.vec.Vec.push_eq_ok_iff.mp hpush
            have hval : at'.val = at_.val + 1 := UScalar.add_eq_ok_iff.mp hnext
            refine ⟨keeps distinct, seen ++ [m], ?_, ?_, ?_⟩
            · change _ = names'.val.take at'.val
              rw [hval, hext, List.take_append_of_le_length (by omega),
                List.take_succ_eq_append_getElem hi, List.map_append, hseen]
              simp [named]
            · intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact inside x hx
              · have : x = m := by simpa using hx
                exact this ▸ mem
            · change out'.val.map _ = _
              rw [hout, List.map_append, List.map_append, sizes]
              simp [count ms rfl]
      · cases hb
    · rintro ⟨out, names, at_⟩ r ⟨distinct, seen, hseen, inside, sizes⟩ hb sh' rfl
      unfold descriptor.field_guards.shape_loop.body at hb
      simp only at hb
      split at hb
      · rename_i hlt
        have hi : at_.val < names.val.length := below.mp hlt
        simp only [index_eq _ _ hi, bind_ok] at hb
        obtain ⟨found, hfound, hb⟩ := bind_ok_iff.mp hb
        split at hb
        · cases hb
        · obtain ⟨⟨r, names1⟩, hms, hb⟩ := bind_ok_iff.mp hb
          simp only at hb
          cases r with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hb
          | Ok ms =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
            obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
            cases hb
      · cases hb
        refine ⟨seen, nodup_of_map (f := fun m => m.name) ?_, inside, sizes⟩
        rw [hseen]
        exact List.Nodup.sublist (List.take_sublist _ _) distinct
  exact all sh rfl

/-- The messages of a shape are the members of distinct schema messages. -/
theorem shape_messages {schema : descriptor.schema.Schema} {resource : descriptor.Resource}
    {sh : descriptor.Shape}
    (h : descriptor.field_guards.shape schema resource = .ok (.Ok sh)) :
    ∃ seen : List descriptor.schema.Message, seen.Nodup ∧
      (∀ m ∈ seen, m ∈ schema.messages.val) ∧
      sh.messages.val.map (fun ms => ms.val.length) =
        seen.map (fun m => m.fields.val.length) := by
  unfold descriptor.field_guards.shape at h
  obtain ⟨empty, _, h⟩ := bind_ok_iff.mp h
  simp only at h
  split at h
  · simp only [bind_ok] at h
    exact walk_messages (resource := resource) (names := alloc.vec.Vec.new Str)
      List.nodup_nil h
  · rw [textClone] at h
    simp only [bind_ok] at h
    obtain ⟨names, hnames, h⟩ := bind_ok_iff.mp h
    refine walk_messages ?_ h
    rw [alloc.vec.Vec.push_eq_ok_iff.mp hnames]
    simp [alloc.vec.Vec.new]

/-- A resource's shape has at most one entry for each message of the schema. -/
theorem shape_length {schema : descriptor.schema.Schema} {resource : descriptor.Resource}
    {sh : descriptor.Shape}
    (h : descriptor.field_guards.shape schema resource = .ok (.Ok sh)) :
    sh.messages.val.length ≤ schema.messages.val.length := by
  obtain ⟨seen, distinct, inside, sizes⟩ := shape_messages h
  have same : sh.messages.val.length = seen.length := by
    simpa using congrArg List.length sizes
  have := sum_le_of_nodup_subset (fun _ => 1) seen schema.messages.val distinct inside
  rw [sum_ones, sum_ones] at this
  omega

/-- All members of a resource's shape together are at most the schema's fields. -/
theorem shape_members {schema : descriptor.schema.Schema} {resource : descriptor.Resource}
    {sh : descriptor.Shape}
    (h : descriptor.field_guards.shape schema resource = .ok (.Ok sh)) :
    (sh.messages.val.map (fun ms => ms.val.length)).sum ≤
      (schema.messages.val.map (fun m => m.fields.val.length)).sum := by
  obtain ⟨seen, distinct, inside, sizes⟩ := shape_messages h
  rw [sizes]
  exact sum_le_of_nodup_subset _ seen schema.messages.val distinct inside

end AuthzProof.ShapeBound
