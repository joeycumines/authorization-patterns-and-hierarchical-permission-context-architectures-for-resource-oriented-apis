module
public import AuthzProof.SchemaDecodeExact
public import AuthzProof.ImportOrder

/-!
Exact relational laws for the schema fields decoding layer:
`Column.read`, `oneofs`, `memberships`, `enqueue`, `columns`, `enum_values`, `read_enums`, `read_extensions`,
`read_level`, `read_types`.
-/

@[expose] public section
open Aeneas.Bounded authz
open Aeneas.Bounded.core.slice.iter
open AuthzProof.SchemaDecodeExact

namespace AuthzProof.SchemaDecodeFieldsExact

-- ---------------------------------------------------------------------------
-- Generic result helpers.

theorem result_exact_of_total_unique {α : Type} {call : Result α} {spec : α → Prop}
    (total : ∃ a, call = .ok a ∧ spec a)
    (unique : ∀ a b, spec a → spec b → a = b) (r : α) :
    call = .ok r ↔ spec r := by
  obtain ⟨actual, eq, valid⟩ := total
  rw [eq, Result.ok.injEq]
  exact ⟨fun same => same ▸ valid, fun other => unique actual r valid other⟩

theorem result_exact_of_total_complete {α : Type} {call : Result α} {spec : α → Prop}
    (total : ∃ a, call = .ok a ∧ spec a)
    (complete : ∀ a, spec a → call = .ok a) (r : α) :
    call = .ok r ↔ spec r := by
  obtain ⟨actual, eq, valid⟩ := total
  constructor
  · intro same
    have h : actual = r := Result.ok.inj (eq.symm.trans same)
    subst r
    exact valid
  · intro other
    exact complete r other

@[simp] theorem decide_true_eq_bool : decide True = true := rfl
@[simp] theorem decide_false_eq_bool : decide False = false := rfl

theorem bne_zero_iff {n : Std.U64} :
    (n != (⟨0, by decide⟩ : Std.U64)) = true ↔ n.val ≠ 0 := by
  rw [bne_iff_ne]
  constructor
  · intro h hv
    apply h
    exact UScalar.val_inj hv
  · intro h same
    exact h (congrArg UScalar.val same)

theorem beq_iff {α : Type} [DecidableEq α] (a b : α) :
    (a == b) = true ↔ a = b := by
  simp

-- ---------------------------------------------------------------------------
-- Record projections with independent semantics.

def numberVal (r : descriptor.record.Record) (n : Std.U32) : Std.U64 :=
  (AuthzProof.Record.Integers r.fields.val n).getLast?.getD ⟨0, by decide⟩

def integerVal (r : descriptor.record.Record) (n : Std.U32) : Option Std.U64 :=
  (AuthzProof.Record.Integers r.fields.val n).getLast?

theorem number_value (r : descriptor.record.Record) (n : Std.U32) :
    descriptor.record.Record.number r n = Result.ok (numberVal r n) := by
  simpa [numberVal] using AuthzProof.Record.number_total r n

theorem integer_value (r : descriptor.record.Record) (n : Std.U32) :
    descriptor.record.Record.integer r n = Result.ok (integerVal r n) := by
  simpa [integerVal] using AuthzProof.Record.integer_total r n

theorem has_bytes_exact (r : descriptor.record.Record) (n : Std.U32) (b : Bool) :
    descriptor.record.Record.has_bytes r n = Result.ok b ↔
      (b = true ↔ ∃ field ∈ r.fields.val,
        AuthzProof.Record.Payload field n) :=
  AuthzProof.Record.has_exact r n b

theorem count_bytes_exact (r : descriptor.record.Record) (n : Std.U32) (c : Std.Usize) :
    descriptor.record.Record.count_bytes r n = Result.ok c ↔
      c.val = (AuthzProof.Record.occurrences r.fields.val n).length :=
  AuthzProof.Record.count_exact r n c

theorem record_string_total (r : descriptor.record.Record) (n : Std.U32) :
    ∃ a, descriptor.record.Record.string r n = .ok a ∧
      AuthzProof.Record.StringMeaning r n a :=
  AuthzProof.Record.string_total r n

theorem record_string_exact (r : descriptor.record.Record) (n : Std.U32)
    (a : Answer Str) :
    descriptor.record.Record.string r n = .ok a ↔
      AuthzProof.Record.StringMeaning r n a :=
  AuthzProof.Record.string_exact r n a

theorem record_strings_total (r : descriptor.record.Record) (n : Std.U32) :
    ∃ a, descriptor.record.Record.strings r n = .ok a ∧
      AuthzProof.Record.StringsMeaning r n a :=
  AuthzProof.Record.strings_total r n

theorem record_strings_exact (r : descriptor.record.Record) (n : Std.U32)
    (a : Answer (alloc.vec.Vec Str)) :
    descriptor.record.Record.strings r n = .ok a ↔
      AuthzProof.Record.StringsMeaning r n a :=
  AuthzProof.Record.strings_exact r n a

theorem record_messages_total (r : descriptor.record.Record) (n : Std.U32) :
    ∃ a, descriptor.record.Record.messages r n = .ok a ∧
      AuthzProof.DescriptorFrames.RecordMessages.Meaning r n a :=
  AuthzProof.DescriptorFrames.RecordMessages.total r n

theorem record_messages_exact (r : descriptor.record.Record) (n : Std.U32)
    (a : Answer (alloc.vec.Vec descriptor.record.Record)) :
    descriptor.record.Record.messages r n = .ok a ↔
      AuthzProof.DescriptorFrames.RecordMessages.Meaning r n a :=
  AuthzProof.DescriptorFrames.RecordMessages.exact r n a

theorem record_merged_total (r : descriptor.record.Record) (n : Std.U32)
    (room : AuthzProof.DescriptorFrames.RecordMerged.allBytes r.fields.val <
      UScalarTy.Usize.size) :
    ∃ a, descriptor.record.Record.merged r n = .ok a ∧
      AuthzProof.DescriptorFrames.RecordMerged.Meaning r n a :=
  AuthzProof.DescriptorFrames.RecordMerged.total r n room

theorem record_merged_exact (r : descriptor.record.Record) (n : Std.U32)
    (room : AuthzProof.DescriptorFrames.RecordMerged.allBytes r.fields.val <
      UScalarTy.Usize.size)
    (a : Answer descriptor.record.Record) :
    descriptor.record.Record.merged r n = .ok a ↔
      AuthzProof.DescriptorFrames.RecordMerged.Meaning r n a :=
  AuthzProof.DescriptorFrames.RecordMerged.exact r n a room

theorem local_total (r : descriptor.record.Record) :
    ∃ a, descriptor.schema.local r = .ok a ∧
      AuthzProof.Symbol.LocalMeaning r a :=
  AuthzProof.Symbol.local_total r

theorem local_exact (r : descriptor.record.Record) (a : Answer Str) :
    descriptor.schema.local r = .ok a ↔
      AuthzProof.Symbol.LocalMeaning r a :=
  AuthzProof.Symbol.local_iff r a

theorem type_name_total (r : descriptor.record.Record) (n : Std.U32) :
    ∃ a, descriptor.schema.type_name r n = .ok a ∧
      AuthzProof.Symbol.TypeMeaning r n a :=
  AuthzProof.Symbol.type_total r n

theorem type_name_exact (r : descriptor.record.Record) (n : Std.U32)
    (a : Answer Str) :
    descriptor.schema.type_name r n = .ok a ↔
      AuthzProof.Symbol.TypeMeaning r n a :=
  AuthzProof.Symbol.type_iff r n a

-- ---------------------------------------------------------------------------
-- `synthetic_membership`.

def MatchesIndex (index : Std.U64) (r : descriptor.record.Record) : Bool :=
  match integerVal r tag9 with
  | none => false
  | some group => if group = index then true else false

def MemberCount (index : Std.U64) : List descriptor.record.Record → Nat
  | [] => 0
  | r :: rest => (if MatchesIndex index r then 1 else 0) + MemberCount index rest

def SyntheticMeaning (fields : Slice descriptor.record.Record) (index : Std.U64)
    (result : Answer Unit) : Prop :=
  match result with
  | .Ok () => MemberCount index fields.val = 1
  | .Err e => e = .InvalidField ∧ MemberCount index fields.val ≠ 1

theorem syntheticMeaning_unique {fields : Slice descriptor.record.Record}
    {index : Std.U64} {a b : Answer Unit}
    (ha : SyntheticMeaning fields index a) (hb : SyntheticMeaning fields index b) : a = b := by
  unfold SyntheticMeaning at ha hb
  cases a with
  | Ok u =>
    cases u
    cases b with
    | Ok u2 =>
      cases u2; rfl
    | Err e =>
      rcases hb with ⟨_, hne⟩
      exact (hne ha).elim
  | Err e =>
    cases b with
    | Ok u =>
      cases u
      rcases ha with ⟨_, hne⟩
      exact (hne hb).elim
    | Err e2 =>
      rcases ha with ⟨he1, _⟩
      rcases hb with ⟨he2, _⟩
      rw [he1, he2]

/-- How many members each group has. -/
theorem memberships_exact (fields : Slice descriptor.record.Record) (groups : Std.Usize) :
    ∃ members : alloc.vec.Vec Std.Usize, descriptor.schema.fields.memberships fields groups = .ok members ∧
      members.val.length = groups.val ∧
      ∀ i : Std.U64, i.val < groups.val → ImportOrder.entry members.val i.val = MemberCount i fields.val := by
  obtain ⟨none, run0, len0, zero⟩ := ImportOrder.counted (body := fun x => descriptor.schema.fields.memberships_loop0.body groups x.1 x.2)
    groups.val groups.bound (fun m i => i ≤ groups.val ∧ m.val.length = i ∧ ∀ j, ImportOrder.entry m.val j = 0)
    (fun m => m.val.length = groups.val ∧ ∀ j, ImportOrder.entry m.val j = 0)
    (fun m i ⟨le, len, zero⟩ => ⟨le, by
      by_cases lt : i.val < groups.val
      · obtain ⟨k, sum, kv⟩ := ImportOrder.next_of_lt lt groups.bound
        have fits : m.val.length + 1 < UScalarTy.Usize.size := by have := groups.bound; omega
        refine .inr ⟨⟨m.val ++ [⟨0, by decide⟩], by simpa using fits⟩, k, ?_, kv, by omega, by simp [len, kv], fun j => ?_⟩
        · unfold descriptor.schema.fields.memberships_loop0.body
          dsimp only
          rw [ite_eq_left (show i < groups from lt), alloc.vec.Vec.push_of_lt _ _ fits, bind_ok, sum]; rfl
        · have := zero j
          unfold ImportOrder.entry at this ⊢
          rcases Nat.lt_trichotomy j m.val.length with h | h | h
          · rwa [List.getElem?_append_left h]
          · subst h; simp
          · rw [List.getElem?_eq_none (by simp; omega)]; rfl
      · refine .inl ⟨m, ?_, by omega, zero⟩
        unfold descriptor.schema.fields.memberships_loop0.body
        dsimp only
        rw [ite_eq_right (show ¬ i < groups from lt)]⟩)
    (alloc.vec.Vec.new _) ⟨0, by decide⟩ ⟨Nat.zero_le _, rfl, fun _ => rfl⟩
  have run0 : descriptor.schema.fields.memberships_loop0 groups (alloc.vec.Vec.new _) ⟨0, by decide⟩ = .ok none := run0
  refine (ImportOrder.over (body := fun x => descriptor.schema.fields.memberships_loop1.body groups x.1 x.2)
    (fun xs m => m.val.length = groups.val ∧ (∀ i : Std.U64, i.val < groups.val →
        ImportOrder.entry m.val i.val + MemberCount i xs = MemberCount i fields.val) ∧
      ∀ j, ImportOrder.entry m.val j + xs.length ≤ fields.val.length)
    (fun _ _ => rfl) (fun r xs m ⟨len, counts, few⟩ => ?turn) fields.val none
    ⟨len0, fun i _ => by rw [zero, Nat.zero_add], fun j => by rw [zero]; omega⟩).elim fun m ⟨run, len, counts, _⟩ => ?done
  case done =>
    have run : descriptor.schema.fields.memberships_loop1 ⟨fields.val⟩ groups none = .ok m := run
    refine ⟨m, ?_, len, fun i lt => by simpa [MemberCount] using counts i lt⟩
    unfold descriptor.schema.fields.memberships
    rw [run0, bind_ok]
    exact (bind_ok ..).trans run
  case turn =>
    have int := integer_value r tag9
    have start : ∀ k, (match integerVal r tag9 with
        | .none => Result.ok (ControlFlow.cont (⟨xs⟩, m))
        | some group => do
          let i ← lift (UScalar.cast .U64 groups)
          if group < i then
            let i1 ← lift (UScalar.cast .Usize group)
            let (i2, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize) m i1
            let i3 ← i2 + (⟨1, by decide⟩ : Std.Usize)
            .ok (.cont (⟨xs⟩, back i3))
          else .ok (.cont (⟨xs⟩, m))) = k → descriptor.schema.fields.memberships_loop1.body groups ⟨r :: xs⟩ m = k := by
      intro k hk
      unfold descriptor.schema.fields.memberships_loop1.body
      refine (bind_ok ..).trans ?_
      dsimp only
      rw [show descriptor.record.Record.integer r ⟨9, by decide⟩ = _ from int, bind_ok]
      exact hk
    have fewer : ∀ j, ImportOrder.entry m.val j + xs.length ≤ fields.val.length := fun j => by
      have := few j; simp only [List.length_cons] at this; omega
    cases g : integerVal r tag9 with
    | none =>
      refine ⟨m, start _ (by rw [g]), len, fun i lt => ?_, fewer⟩
      have := counts i lt
      simpa [MemberCount, MatchesIndex, g] using this
    | some group =>
      have wide : (UScalar.cast .U64 groups).val = groups.val := UScalar.cast_val_of_lt groups (Nat.lt_of_lt_of_le groups.bound (by decide))
      by_cases inside : group.val < groups.val
      · have narrow : (UScalar.cast .Usize group).val = group.val := UScalar.cast_val_of_lt group (Nat.lt_of_lt_of_le group.bound (by decide))
        have lt : (UScalar.cast .Usize group : Std.Usize).val < m.val.length := by rw [narrow, len]; exact inside
        have old := (congrArg (ImportOrder.entry m.val) narrow).symm.trans (ImportOrder.entry_at lt)
        have most := few group.val
        have fits : m.val[(UScalar.cast .Usize group : Std.Usize).val].val + 1 < UScalarTy.Usize.size := by
          have := fields.bound; simp only [List.length_cons] at most; omega
        obtain ⟨more, sum, mv⟩ : ∃ k : Std.Usize, (m.val[(UScalar.cast .Usize group : Std.Usize).val] + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok k ∧
            k.val = m.val[(UScalar.cast .Usize group : Std.Usize).val].val + 1 := ⟨_, UScalar.add_of_lt _ _ fits, rfl⟩
        have now := ImportOrder.entry_set m (UScalar.cast .Usize group) lt more
        refine ⟨Slice.set m (UScalar.cast .Usize group) more, start _ ?_, by simpa using len, fun i lt' => ?_, fun j => ?_⟩
        · rw [g]
          dsimp only
          refine (bind_ok ..).trans ?_
          rw [ite_eq_left (show group < UScalar.cast .U64 groups from show group.val < _ by rw [wide]; exact inside)]
          refine (bind_ok ..).trans ?_
          rw [alloc.vec.Vec.index_mut_usize_eq, Slice.index_mut_usize_of_lt _ _ (by simpa using lt), bind_ok]
          exact congrArg (· >>= _) sum
        · have := counts i lt'
          rw [now, narrow]
          by_cases e : i = group
          · subst e; simp only [MemberCount, MatchesIndex, g] at this; simp only [ite_true] at this ⊢; omega
          · have ne : i.val ≠ group.val := fun h => e (UScalar.val_inj h)
            simp only [MemberCount, MatchesIndex, g, Ne.symm e, ite_false, Bool.false_eq_true, Nat.zero_add] at this
            simpa [ne] using this
        · rw [now, narrow]
          have := few j; simp only [List.length_cons] at this
          by_cases e : j = group.val
          · subst e; simp only [ite_true]; omega
          · simp only [e, ite_false]; omega
      · refine ⟨m, start _ ?_, len, fun i lt => ?_, fewer⟩
        · rw [g]
          dsimp only
          refine (bind_ok ..).trans ?_
          rw [ite_eq_right (show ¬ group < UScalar.cast .U64 groups from fun h => inside (by have h : group.val < _ := h; rwa [wide] at h))]
        · have := counts i lt
          have ne : group ≠ i := fun h => inside (h ▸ lt)
          simpa [MemberCount, MatchesIndex, g, ne] using this

/-! ## Keys for numbers -/

/-- What a key spells, least significant byte first. -/
def worth : List Std.U8 → Nat
  | [] => 0
  | b :: bs => b.val + 256 * worth bs

private theorem key_loop (m : Nat) : ∀ (key : alloc.vec.Vec Std.U8) (rest : Std.Usize) (k : Nat), rest.val < 256 ^ m → m < k →
    key.val.length + m < UScalarTy.Usize.size →
    ∃ v ds, iterate (fun x => descriptor.schema.fields.number_key_loop.body x.1 x.2) k (key, rest) = .ok v ∧
      v.val = key.val ++ ds ∧ worth ds = rest.val ∧ ds.length ≤ m := by
  induction m with
  | zero =>
    intro key rest k small lt _
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have zero : rest.val = 0 := by simpa using small
    refine ⟨key, [], ?_, by simp, zero.symm, Nat.le_refl _⟩
    have e : descriptor.schema.fields.number_key_loop.body key rest = .ok (.done key) := by
      unfold descriptor.schema.fields.number_key_loop.body
      rw [ite_eq_right (show ¬ rest > (⟨0, by decide⟩ : Std.Usize) from fun h => by have h : 0 < rest.val := h; omega)]
    simp only [iterate, e]
  | succ m ih =>
    intro key rest k small lt room
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    by_cases zero : rest.val = 0
    · refine ⟨key, [], ?_, by simp, zero.symm, Nat.zero_le _⟩
      have e : descriptor.schema.fields.number_key_loop.body key rest = .ok (.done key) := by
        unfold descriptor.schema.fields.number_key_loop.body
        rw [ite_eq_right (show ¬ rest > (⟨0, by decide⟩ : Std.Usize) from fun h => by have h : 0 < rest.val := h; omega)]
      simp only [iterate, e]
    · obtain ⟨low, lowRun, lowV⟩ : ∃ l : Std.Usize, (rest % (⟨256, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok l ∧ l.val = rest.val % 256 :=
        ⟨_, UScalar.mod_of_ne_zero rest ⟨256, by decide⟩ (by decide), rfl⟩
      obtain ⟨high, highRun, highV⟩ : ∃ l : Std.Usize, (rest / (⟨256, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok l ∧ l.val = rest.val / 256 :=
        ⟨_, UScalar.div_of_ne_zero rest ⟨256, by decide⟩ (by decide), rfl⟩
      have fits : key.val.length + 1 < UScalarTy.Usize.size := by omega
      let key' : alloc.vec.Vec Std.U8 := ⟨key.val ++ [UScalar.cast .U8 low], by simpa using fits⟩
      have e : descriptor.schema.fields.number_key_loop.body key rest = .ok (.cont (key', high)) := by
        unfold descriptor.schema.fields.number_key_loop.body
        rw [ite_eq_left (show rest > (⟨0, by decide⟩ : Std.Usize) from show 0 < rest.val by omega), lowRun, bind_ok]
        refine (bind_ok ..).trans ?_
        rw [alloc.vec.Vec.push_of_lt _ _ fits, bind_ok, highRun]; rfl
      obtain ⟨v, ds, run, split, value, len⟩ := ih key' high k (by rw [highV]; rw [Nat.pow_succ] at small; exact Nat.div_lt_of_lt_mul (by omega))
        (by omega) (by simp [key']; omega)
      have byte : (UScalar.cast .U8 low).val = rest.val % 256 := by
        rw [UScalar.cast_val_of_lt (t := .U8) low (show low.val < UScalarTy.U8.size from (by omega : low.val < 256)), lowV]
      refine ⟨v, UScalar.cast .U8 low :: ds, by simp only [iterate, e]; exact run, by simp [split, key'], ?_, by simp; omega⟩
      simp only [worth, byte, value, highV]; omega

theorem number_key_total (n : Std.U32) : ∃ v, descriptor.schema.fields.number_key n = .ok v ∧ worth v.val = n.val ∧ v.val.length ≤ 4 := by
  have wide : (UScalar.cast .Usize n : Std.Usize).val = n.val := UScalar.cast_val_of_lt n (Nat.lt_of_lt_of_le n.bound (by decide))
  have small : n.val < 256 ^ 4 := n.bound
  obtain ⟨v, ds, run, split, value, len⟩ := key_loop 4 (alloc.vec.Vec.new _) (UScalar.cast .Usize n) (UScalarTy.Usize.size - n.val) (by rw [wide]; exact small)
    (Nat.lt_sub_of_add_lt (Nat.lt_of_lt_of_le (show 4 + n.val < 4 + 256 ^ 4 by omega) (by decide))) (by decide)
  have split : v.val = ds := split
  refine ⟨v, ?_, by rw [split, value, wide], split ▸ len⟩
  unfold descriptor.schema.fields.number_key
  refine (bind_ok ..).trans ?_
  change iterate _ (UScalarTy.Usize.size - (UScalar.cast .Usize n : Std.Usize).val) _ = _
  rw [wide]; exact run

/-- The key of a number. -/
def keyOf (n : Std.U32) : Table.Bytes :=
  match descriptor.schema.fields.number_key n with
  | .ok v => v.val
  | _ => []

theorem number_key_runs (n : Std.U32) : ∃ v, descriptor.schema.fields.number_key n = .ok v ∧ v.val = keyOf n ∧ Table.Short v.val := by
  obtain ⟨v, run, _, len⟩ := number_key_total n
  exact ⟨v, run, by rw [keyOf, run], Nat.lt_of_le_of_lt (show 9 * (v.val.length + 1) ≤ 45 by omega) (by decide)⟩

/-- No two numbers share a key. -/
theorem keyOf_inj {a b : Std.U32} (h : keyOf a = keyOf b) : a = b := by
  obtain ⟨v, run, value, _⟩ := number_key_total a
  obtain ⟨w, run', value', _⟩ := number_key_total b
  rw [keyOf, keyOf, run, run'] at h
  have h : v.val = w.val := h
  exact UScalar.val_inj (by rw [← value, ← value', h])

end AuthzProof.SchemaDecodeFieldsExact
