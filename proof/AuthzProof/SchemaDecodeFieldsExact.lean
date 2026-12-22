module
public import AuthzProof.SchemaDecodeExact

/-!
Exact relational laws for the schema fields decoding layer:
`Column.read`, `oneofs`, `synthetic_membership`, `duplicate_column`,
`enqueue`, `columns`, `enum_values`, `read_enums`, `read_extensions`,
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

def CheckSymbolMeaning (schema : descriptor.schema.Schema) (name1 : Str) :
    Answer Unit → Prop
  | .Ok () =>
      (∀ m ∈ schema.messages.val, m.name ≠ name1) ∧
      (∀ s ∈ schema.services.val, s.name ≠ name1) ∧
      (∀ e ∈ schema.enums.val, e.name ≠ name1)
  | .Err error =>
      error = descriptor.RegistrationError.DuplicateSymbol ∧
        ((∃ m ∈ schema.messages.val, m.name = name1) ∨
         (∃ s ∈ schema.services.val, s.name = name1) ∨
         (∃ e ∈ schema.enums.val, e.name = name1))

theorem check_symbol_total (schema : descriptor.schema.Schema) (name1 : Str) :
    ∃ a, descriptor.schema.Schema.check_symbol schema name1 = .ok a ∧
      CheckSymbolMeaning schema name1 a := by
  obtain ⟨m,me,hm⟩ := Lookup.message schema name1
  obtain ⟨s,se,hs⟩ := Lookup.service schema name1
  obtain ⟨e,ee,he⟩ := Lookup.enumeration schema name1
  unfold descriptor.schema.Schema.check_symbol
  cases m with
  | some x =>
    rw [Scan.Lookup] at hm
    exact ⟨.Err .DuplicateSymbol,by rw [me]; rfl,rfl,.inl ⟨x,Scan.First.mem hm,hm.1⟩⟩
  | none =>
    cases s with
    | some x =>
      rw [Scan.Lookup] at hs
      exact ⟨.Err .DuplicateSymbol,by rw [me,se]; rfl,rfl,.inr (.inl ⟨x,Scan.First.mem hs,hs.1⟩)⟩
    | none =>
      cases e with
      | some x =>
        rw [Scan.Lookup] at he
        exact ⟨.Err .DuplicateSymbol,by rw [me,se,ee]; rfl,rfl,.inr (.inr ⟨x,Scan.First.mem he,he.1⟩)⟩
      | none =>
        exact ⟨.Ok (),by rw [me,se,ee]; rfl,hm,hs,he⟩

theorem checkSymbolMeaning_unique (schema : descriptor.schema.Schema) (name1 : Str)
    {a b : Answer Unit} (ha : CheckSymbolMeaning schema name1 a)
    (hb : CheckSymbolMeaning schema name1 b) : a = b := by
  cases a with
  | Ok u =>
    cases u
    cases b with
    | Ok u2 =>
      cases u2
      rfl
    | Err e =>
      rcases ha with ⟨hm, hs, he⟩
      rcases hb with ⟨_, hm2 | hs2 | he2⟩
      · rcases hm2 with ⟨m, mmem, hname⟩
        exact (hm m mmem hname).elim
      · rcases hs2 with ⟨sv, smem, hname⟩
        exact (hs sv smem hname).elim
      · rcases he2 with ⟨en, emem, hname⟩
        exact (he en emem hname).elim
  | Err e =>
    cases b with
    | Ok u2 =>
      cases u2
      rcases ha with ⟨_, hm2 | hs2 | he2⟩
      · rcases hm2 with ⟨m, mmem, hname⟩
        rcases hb with ⟨hm, _, _⟩
        exact (hm m mmem hname).elim
      · rcases hs2 with ⟨sv, smem, hname⟩
        rcases hb with ⟨_, hs, _⟩
        exact (hs sv smem hname).elim
      · rcases he2 with ⟨en, emem, hname⟩
        rcases hb with ⟨_, _, he⟩
        exact (he en emem hname).elim
    | Err e2 =>
      rcases ha with ⟨he1, _⟩
      rcases hb with ⟨he2, _⟩
      rw [he1, he2]

theorem check_symbol_exact (schema : descriptor.schema.Schema) (name1 : Str)
    (a : Answer Unit) :
    descriptor.schema.Schema.check_symbol schema name1 = .ok a ↔
      CheckSymbolMeaning schema name1 a :=
  result_exact_of_total_unique (check_symbol_total schema name1)
    (fun _ _ ha hb => checkSymbolMeaning_unique schema name1 ha hb) a

-- ---------------------------------------------------------------------------
-- `duplicate_column`.

def DupList (xs : List descriptor.schema.Column)
    (field : descriptor.schema.Column) (b : Bool) : Prop :=
  b = true ↔ ∃ prior ∈ xs,
    prior.name = field.name ∨ prior.number = field.number

def DupMeaning (columns : Slice descriptor.schema.Column)
    (field : descriptor.schema.Column) (b : Bool) : Prop :=
  DupList columns.val field b

theorem dupMeaning_unique {columns : Slice descriptor.schema.Column}
    {field : descriptor.schema.Column} {a b : Bool}
    (ha : DupMeaning columns field a) (hb : DupMeaning columns field b) : a = b := by
  unfold DupMeaning DupList at ha hb
  cases a <;> cases b
  · rfl
  · have h : ∃ prior ∈ columns.val,
        prior.name = field.name ∨ prior.number = field.number := hb.mp rfl
    have hf : false = true := ha.mpr h
    cases hf
  · have h : ∃ prior ∈ columns.val,
        prior.name = field.name ∨ prior.number = field.number := ha.mp rfl
    have hf : false = true := hb.mpr h
    cases hf
  · rfl

private theorem dup_loop_runs (xs : List descriptor.schema.Column)
    (field : descriptor.schema.Column) :
    ∃ n b, n ≤ xs.length + 1 ∧
      Runs (fun it => descriptor.schema.fields.duplicate_column_loop.body field it) ⟨xs⟩ n (.ok b) ∧
      DupList xs field b := by
  induction xs with
  | nil =>
    refine ⟨1, false, by simp, .done ?_, ?_⟩
    · simp [descriptor.schema.fields.duplicate_column_loop.body,
        core.slice.iter.IteratorSliceIter.next_nil]
    · unfold DupList
      constructor
      · intro h; cases h
      · rintro ⟨prior, mem, _⟩; simp at mem
  | cons prior rest ih =>
    by_cases sameName : prior.name = field.name
    · have heq : alloc.string.String.eq prior.name field.name = .ok true := by
        rw [AuthzProof.textEquality]
        simp [sameName]
      refine ⟨1, true, by simp, .done ?_, ?_⟩
      · simp [descriptor.schema.fields.duplicate_column_loop.body,
          core.slice.iter.IteratorSliceIter.next_cons, heq]
      · unfold DupList
        constructor
        · intro _; exact ⟨prior, List.mem_cons_self, Or.inl sameName⟩
        · intro _; rfl
    · have heq : alloc.string.String.eq prior.name field.name = .ok false := by
        rw [AuthzProof.textEquality]
        simp [sameName]
      by_cases sameNum : prior.number = field.number
      · refine ⟨1, true, by simp, .done ?_, ?_⟩
        · simp [descriptor.schema.fields.duplicate_column_loop.body,
            core.slice.iter.IteratorSliceIter.next_cons, heq, sameNum]
        · unfold DupList
          constructor
          · intro _; exact ⟨prior, List.mem_cons_self, Or.inr sameNum⟩
          · intro _; rfl
      · obtain ⟨n, b, bound, run, spec⟩ := ih
        refine ⟨n + 1, b, by simp; omega, .cont ?_ run, ?_⟩
        · simp [descriptor.schema.fields.duplicate_column_loop.body,
            core.slice.iter.IteratorSliceIter.next_cons, heq, sameNum]
        · unfold DupList at spec ⊢
          constructor
          · intro hb
            rcases spec.mp hb with ⟨prior', mem, hcase⟩
            exact ⟨prior', List.mem_cons_of_mem prior mem, hcase⟩
          · rintro ⟨prior', mem, hcase⟩
            rw [List.mem_cons] at mem
            rcases mem with rfl | mem
            · rcases hcase with hn | hn
              · exact (sameName hn).elim
              · exact (sameNum hn).elim
            · exact spec.mpr ⟨prior', mem, hcase⟩

theorem duplicate_column_total (columns : Slice descriptor.schema.Column)
    (field : descriptor.schema.Column) :
    ∃ b, descriptor.schema.fields.duplicate_column columns field = .ok b ∧
      DupMeaning columns field b := by
  obtain ⟨n, b, bound, run, spec⟩ := dup_loop_runs columns.val field
  have eq : descriptor.schema.fields.duplicate_column columns field = .ok b := by
    unfold descriptor.schema.fields.duplicate_column
      descriptor.schema.fields.duplicate_column_loop
    have hiter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter columns =
        .ok ⟨columns.val⟩ := rfl
    simp only [hiter, bind_ok]
    exact run.iterate_eq bound
  exact ⟨b, eq, spec⟩

theorem duplicate_column_exact (columns : Slice descriptor.schema.Column)
    (field : descriptor.schema.Column) (b : Bool) :
    descriptor.schema.fields.duplicate_column columns field = .ok b ↔
      DupMeaning columns field b :=
  result_exact_of_total_unique (duplicate_column_total columns field)
    (fun _ _ ha hb => dupMeaning_unique ha hb) b

-- ---------------------------------------------------------------------------
-- `synthetic_membership`.

def MatchesIndex (index : Std.U64) (r : descriptor.record.Record) : Bool :=
  match integerVal r tag9 with
  | none => false
  | some group => if group = index then true else false

def MemberCount (index : Std.U64) : List descriptor.record.Record → Nat
  | [] => 0
  | r :: rest => (if MatchesIndex index r then 1 else 0) + MemberCount index rest

private theorem synthetic_loop_runs (index : Std.U64)
    (xs : List descriptor.record.Record) (members : Std.I32) (k : Nat)
    (hval : members.val = Int.ofNat k)
    (hroom : k + xs.length < 2147483648) :
    ∃ steps out, steps ≤ xs.length + 1 ∧
      Runs (fun st => descriptor.schema.fields.synthetic_membership_loop.body index st.1 st.2)
        (⟨xs⟩, members) steps (.ok out) ∧
      out.val = Int.ofNat (k + MemberCount index xs) := by
  induction xs generalizing members k with
  | nil =>
    refine ⟨1, members, by simp, .done ?_, by simp [hval, MemberCount]⟩
    simp [descriptor.schema.fields.synthetic_membership_loop.body,
      core.slice.iter.IteratorSliceIter.next_nil]
  | cons r rest ih =>
    have hint := integer_value r tag9
    have hlt : k + (rest.length + 1) < 2147483648 := by simpa using hroom
    have hrestRoom : k + 1 + rest.length < 2147483648 := by omega
    have hrestRoom' : k + rest.length < 2147483648 := by omega
    cases hiv : integerVal r tag9 with
    | none =>
      have step : descriptor.schema.fields.synthetic_membership_loop.body index ⟨r :: rest⟩ members =
          Result.ok (.cont (⟨rest⟩, members)) := by
        simp [descriptor.schema.fields.synthetic_membership_loop.body,
          core.slice.iter.IteratorSliceIter.next_cons, hint, hiv]
      obtain ⟨steps, out, bound, run, outv⟩ := ih members k hval hrestRoom'
      refine ⟨steps + 1, out, by simp; omega, .cont step run, ?_⟩
      simpa [MemberCount, MatchesIndex, hiv] using outv
    | some group =>
      by_cases same : group = index
      · have hvalInt : (k : Int) = members.val := by
          change Int.ofNat k = members.val
          exact hval.symm
        have hnextNat : k + 1 < 2147483648 := by omega
        have nextBound : -(2147483648 : Int) ≤ members.val + 1 ∧
            members.val + 1 < 2147483648 := by
          rw [← hvalInt]
          constructor <;> omega
        let next : Std.I32 := ⟨members.val + 1, nextBound⟩
        have addOk : members + (⟨1, by decide⟩ : Std.I32) = Result.ok next := by
          rw [IScalar.add_eq_ok_iff]
        have nextVal : next.val = Int.ofNat (k + 1) := by
          dsimp [next]
          rw [hvalInt]
        have step : descriptor.schema.fields.synthetic_membership_loop.body index ⟨r :: rest⟩ members =
            Result.ok (.cont (⟨rest⟩, next)) := by
          simp [descriptor.schema.fields.synthetic_membership_loop.body,
            core.slice.iter.IteratorSliceIter.next_cons, hint, hiv, same, addOk]
        obtain ⟨steps, out, bound, run, outv⟩ := ih next (k + 1) nextVal hrestRoom
        refine ⟨steps + 1, out, by simp; omega, .cont step run, ?_⟩
        have hc : MemberCount index (r :: rest) = 1 + MemberCount index rest := by
          simp [MemberCount, MatchesIndex, hiv, same]
        rw [outv, hc]
        congr 1
        omega
      · have groupNe : group ≠ index := same
        have step : descriptor.schema.fields.synthetic_membership_loop.body index ⟨r :: rest⟩ members =
            Result.ok (.cont (⟨rest⟩, members)) := by
          simp [descriptor.schema.fields.synthetic_membership_loop.body,
            core.slice.iter.IteratorSliceIter.next_cons, hint, hiv, groupNe]
        obtain ⟨steps, out, bound, run, outv⟩ := ih members k hval hrestRoom'
        refine ⟨steps + 1, out, by simp; omega, .cont step run, ?_⟩
        have hc : MemberCount index (r :: rest) = MemberCount index rest := by
          simp [MemberCount, MatchesIndex, hiv, groupNe]
        rw [outv, hc]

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

theorem synthetic_membership_total (fields : Slice descriptor.record.Record)
    (index : Std.U64) (room : fields.val.length < 2147483648) :
    ∃ result, descriptor.schema.fields.synthetic_membership fields index = .ok result ∧
      SyntheticMeaning fields index result := by
  have hroom : (0 : Nat) + fields.val.length < 2147483648 := by simpa using room
  obtain ⟨steps, out, bound, run, outv⟩ :=
    synthetic_loop_runs index fields.val ⟨0, by decide⟩ 0 rfl hroom
  have hiter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter fields =
      .ok ⟨fields.val⟩ := rfl
  have loopEq : descriptor.schema.fields.synthetic_membership_loop
      ⟨fields.val⟩ index (⟨0, by decide⟩ : Std.I32) = .ok out := by
    unfold descriptor.schema.fields.synthetic_membership_loop
    exact run.iterate_eq bound
  by_cases hone : out = (⟨1, by decide⟩ : Std.I32)
  · have hcount : MemberCount index fields.val = 1 := by
      have hv : out.val = (1 : Int) := by
        rw [hone]
      rw [outv] at hv
      simp only [Nat.zero_add] at hv
      exact Int.ofNat_inj.mp (by simpa using hv)
    refine ⟨.Ok (), ?_, hcount⟩
    simp [descriptor.schema.fields.synthetic_membership, bind_ok, loopEq, hone]
  · have hcount : MemberCount index fields.val ≠ 1 := by
      intro hc
      apply hone
      apply IScalar.val_inj
      rw [outv, hc]
      rfl
    refine ⟨.Err .InvalidField, ?_, rfl, hcount⟩
    simp [descriptor.schema.fields.synthetic_membership, bind_ok, loopEq, hone]

theorem synthetic_membership_exact (fields : Slice descriptor.record.Record)
    (index : Std.U64) (room : fields.val.length < 2147483648)
    (result : Answer Unit) :
    descriptor.schema.fields.synthetic_membership fields index = .ok result ↔
      SyntheticMeaning fields index result :=
  result_exact_of_total_unique (synthetic_membership_total fields index room)
    (fun _ _ ha hb => syntheticMeaning_unique ha hb) result
