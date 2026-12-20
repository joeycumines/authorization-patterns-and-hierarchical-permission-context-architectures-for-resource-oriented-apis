module
public import AuthzProof.ClientGatewayLaws
public import AuthzProof.Segments
public import AuthzProof.CatalogInterpret
public import AuthzProof.CatalogSize

/-!
# Exact semantics of descriptor schema decoding

This module relates the unedited generated functions for
`descriptor.schema.Schema.decode` and every helper in its pipeline to
independent relational specifications.  Capacity premises are explicit in
internal helper laws and are discharged from the 16 MiB descriptor-frame cap
at the public entry point.
-/

@[expose] public section
set_option linter.unusedSimpArgs false
open Aeneas.Bounded authz
open Aeneas.Bounded.core.slice.iter
namespace AuthzProof.SchemaDecodeExact

abbrev Answer (α : Type) := core.result.Result α descriptor.RegistrationError

-- ---------------------------------------------------------------------------
-- Generic answer relations and loop helpers.

/-- A relation on the inner `Result` returned by a generated answer function. -/
abbrev Rel (α : Type) := Answer α → Prop

def Pure {α : Type} (x : α) : Rel α := fun r => r = .Ok x

def Fail {α : Type} (e : descriptor.RegistrationError) : Rel α := fun r => r = .Err e

def Bind {α β : Type} (P : Rel α) (Q : α → Rel β) : Rel β
  | .Ok b => ∃ a, P (.Ok a) ∧ Q a (.Ok b)
  | .Err e => P (.Err e) ∨ ∃ a, P (.Ok a) ∧ Q a (.Err e)

theorem Bind.unique {α β : Type} {P : Rel α} {Q : α → Rel β}
    (hP : ∀ a b, P a → P b → a = b)
    (hQ : ∀ x a b, Q x a → Q x b → a = b) :
    ∀ a b, Bind P Q a → Bind P Q b → a = b := by
  intro a b ha hb
  cases a with
  | Ok a =>
    obtain ⟨x, hpx, hqx⟩ := ha
    cases b with
    | Ok b =>
      obtain ⟨y, hpy, hqy⟩ := hb
      have hxy : x = y := core.result.Result.Ok.inj (hP _ _ hpx hpy)
      subst hxy
      have hb : core.result.Result.Ok a = core.result.Result.Ok b := hQ x _ _ hqx hqy
      exact congrArg core.result.Result.Ok (core.result.Result.Ok.inj hb)
    | Err eb =>
      rcases hb with hpe | ⟨y, hpy, hqy⟩
      · cases hP _ _ hpx hpe
      · have hxy : x = y := core.result.Result.Ok.inj (hP _ _ hpx hpy)
        subst hxy
        cases hQ x _ _ hqx hqy
  | Err ea =>
    cases b with
    | Ok b =>
      obtain ⟨y, hpy, hqy⟩ := hb
      rcases ha with hpe | ⟨x, hpx, hqx⟩
      · cases hP _ _ hpe hpy
      · have hxy : x = y := core.result.Result.Ok.inj (hP _ _ hpx hpy)
        subst hxy
        cases hQ x _ _ hqx hqy
    | Err eb =>
      rcases ha with hpea | ⟨x, hpx, hqx⟩
      · rcases hb with hpeb | ⟨y, hpy, hqy⟩
        · exact congrArg core.result.Result.Err (core.result.Result.Err.inj (hP _ _ hpea hpeb))
        · cases hP _ _ hpea hpy
      · rcases hb with hpeb | ⟨y, hpy, hqy⟩
        · cases hP _ _ hpx hpeb
        · have hxy : x = y := core.result.Result.Ok.inj (hP _ _ hpx hpy)
          subst hxy
          have hb : core.result.Result.Err ea = core.result.Result.Err eb := hQ x _ _ hqx hqy
          exact congrArg core.result.Result.Err (core.result.Result.Err.inj hb)


private theorem loop_left_done {σ α : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ α)) (x : σ) (y : α)
    (h : body x = .ok (.done y)) (hpos : 0 < LoopBound.steps x) :
    loop body x = .ok y := by
  have hpos' : LoopBound.steps x = (LoopBound.steps x - 1) + 1 := by omega
  unfold loop
  rw [hpos']
  simp [iterate, h]

private theorem loop_left_cont {σ α : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ α)) (x x' : σ)
    (h : body x = .ok (.cont x')) (hpos : 0 < LoopBound.steps x) :
    loop body x = iterate body (LoopBound.steps x - 1) x' := by
  have hpos' : LoopBound.steps x = (LoopBound.steps x - 1) + 1 := by omega
  unfold loop
  rw [hpos']
  simp [iterate, h]

private def decAnswer (r : Result (Answer α)) (x : α) : Prop := r = .ok (.Ok x)

-- ---------------------------------------------------------------------------
-- `qualified` and `json_name`.

def Qualified (a b out : name.Text) : Prop :=
  (a.val = [] ∧ out = b) ∨
  (a.val ≠ [] ∧ out.val = a.val ++ (⟨46, by decide⟩ : Std.U8) :: b.val)

theorem Qualified.unique {a b out₁ out₂ : name.Text}
    (h₁ : Qualified a b out₁) (h₂ : Qualified a b out₂) : out₁ = out₂ := by
  rcases h₁ with ⟨e₁, rfl⟩ | ⟨n₁, v₁⟩ <;> rcases h₂ with ⟨e₂, rfl⟩ | ⟨n₂, v₂⟩
  · rfl
  · exact (n₂ e₁).elim
  · exact (n₁ e₂).elim
  · exact Slice.val_inj (v₁.trans v₂.symm)

theorem qualified_ok_iff (a b out : name.Text)
    (room : a.val.length + 1 + b.val.length < UScalarTy.Usize.size) :
    name.Text.qualified a b = .ok out ↔ Qualified a b out := by
  obtain ⟨expected, eq, spec⟩ := AuthzProof.Text.qualified a b room
  rw [eq, Result.ok.injEq]
  constructor
  · intro same; exact same ▸ spec
  · intro other
    cases spec with
    | inl left =>
      rcases other with ⟨empty, same⟩ | ⟨ne, _⟩
      · exact left.2.trans same.symm
      · exact (ne left.1).elim
    | inr right =>
      rcases other with ⟨empty, _⟩ | ⟨_, bytes⟩
      · exact (right.1 empty).elim
      · exact Slice.val_inj (right.2.trans bytes.symm)

theorem qualified_total (a b : name.Text)
    (room : a.val.length + 1 + b.val.length < UScalarTy.Usize.size) :
    ∃ out, name.Text.qualified a b = .ok out ∧ Qualified a b out := by
  obtain ⟨out, eq, spec⟩ := AuthzProof.Text.qualified a b room
  exact ⟨out, eq, spec⟩

-- `json_name`: underscore suppresses output and uppercases a following ASCII
-- lower-case byte once.

theorem sub32_lt (b : Std.U8) : b.val - 32 < UScalarTy.U8.size := by
  have hsz : UScalarTy.U8.size = 256 := rfl
  have hb := b.bound
  omega

def sub32 (b : Std.U8) : Std.U8 := ⟨b.val - 32, sub32_lt b⟩

theorem u8_sub32_ok (b : Std.U8) (h : 97 ≤ b.val ∧ b.val ≤ 122) :
    b - (⟨32, by decide⟩ : Std.U8) = Result.ok (sub32 b) := by
  have hle : (⟨32, by decide⟩ : Std.U8).val ≤ b.val := by
    change 32 ≤ b.val; omega
  rw [UScalar.sub_of_le b (⟨32, by decide⟩ : Std.U8) hle]
  rfl

theorem u8_sub32_fail (b : Std.U8) (h : b.val < 32) :
    b - (⟨32, by decide⟩ : Std.U8) = Result.fail .integerOverflow := by
  rw [UScalar.sub_eq_fail_iff]
  refine ⟨?_, rfl⟩
  change b.val < 32
  exact h

inductive JsonBytes : Bool → List Std.U8 → List Std.U8 → Prop
  | nil (upper : Bool) : JsonBytes upper [] []
  | underscore {upper : Bool} {b : Std.U8} {rest out : List Std.U8}
      (h : b.val = 95) (tail : JsonBytes true rest out) :
      JsonBytes upper (b :: rest) out
  | upper {b : Std.U8} {rest out : List Std.U8}
      (h : b.val ≠ 95) (lo : 97 ≤ b.val) (hi : b.val ≤ 122)
      (tail : JsonBytes false rest out) :
      JsonBytes true (b :: rest) (sub32 b :: out)
  | plain {upper : Bool} {b : Std.U8} {rest out : List Std.U8}
      (h : b.val ≠ 95)
      (notupper : ¬ (upper = true ∧ 97 ≤ b.val ∧ b.val ≤ 122))
      (tail : JsonBytes false rest out) :
      JsonBytes upper (b :: rest) (b :: out)

theorem JsonBytes.unique {upper : Bool} {xs a b : List Std.U8}
    (left : JsonBytes upper xs a) (right : JsonBytes upper xs b) : a = b := by
  induction xs generalizing upper a b with
  | nil =>
    cases left; cases right; rfl
  | cons x xs ih =>
    cases left with
    | underscore h1 t1 =>
      cases right with
      | underscore h2 t2 => exact ih t1 t2
      | upper h _ _ _ => exact (h h1).elim
      | plain h _ _ => exact (h h1).elim
    | upper h1 lo1 hi1 t1 =>
      cases right with
      | underscore h2 _ => exact (h1 h2).elim
      | upper h2 lo2 hi2 t2 =>
        have tail := ih t1 t2
        exact congrArg (List.cons (sub32 x)) tail
      | plain h2 notu _ =>
        exact (notu ⟨rfl, lo1, hi1⟩).elim
    | plain h1 notu1 t1 =>
      cases right with
      | underscore h2 _ => exact (h1 h2).elim
      | upper h2 lo2 hi2 _ => exact (notu1 ⟨rfl, lo2, hi2⟩).elim
      | plain h2 notu2 t2 =>
        exact congrArg (List.cons x) (ih t1 t2)

def JsonNameMeaning (t out : name.Text) : Prop :=
  JsonBytes false t.val out.val

private theorem json_body_underscore (b : Std.U8) (rest : List Std.U8)
    (word : alloc.vec.Vec Std.U8) (upper : Bool) (h : b.val = 95) :
    name.Text.json_name_loop.body ⟨b :: rest⟩ word upper =
      .ok (.cont (⟨rest⟩, word, true)) := by
  have hb : b = (⟨95, by decide⟩ : Std.U8) := UScalar.val_inj h
  subst hb
  simp [name.Text.json_name_loop.body, IteratorSliceIter.next_cons]

private theorem json_body_upper (b : Std.U8) (rest : List Std.U8)
    (word word' : alloc.vec.Vec Std.U8)
    (hne : b.val ≠ 95) (lo : 97 ≤ b.val) (hi : b.val ≤ 122)
    (push : word.push (sub32 b) = Result.ok word') :
    name.Text.json_name_loop.body ⟨b :: rest⟩ word true =
      .ok (.cont (⟨rest⟩, word', false)) := by
  have hne' : b ≠ (⟨95, by decide⟩ : Std.U8) := fun h => hne (congrArg UScalar.val h)
  have ge : b ≥ (⟨97, by decide⟩ : Std.U8) := lo
  have le : b ≤ (⟨122, by decide⟩ : Std.U8) := hi
  have sub : b - (⟨32, by decide⟩ : Std.U8) = Result.ok (sub32 b) :=
    u8_sub32_ok b ⟨lo, hi⟩
  simp [name.Text.json_name_loop.body, IteratorSliceIter.next_cons, hne', ge, le, sub, push]

private theorem json_body_plain (b : Std.U8) (rest : List Std.U8)
    (word word' : alloc.vec.Vec Std.U8) (upper : Bool)
    (hne : b.val ≠ 95)
    (notup : ¬ (upper = true ∧ 97 ≤ b.val ∧ b.val ≤ 122))
    (push : word.push b = Result.ok word') :
    name.Text.json_name_loop.body ⟨b :: rest⟩ word upper =
      .ok (.cont (⟨rest⟩, word', false)) := by
  have hne' : b ≠ (⟨95, by decide⟩ : Std.U8) := fun h => hne (congrArg UScalar.val h)
  cases upper with
  | false =>
    simp [name.Text.json_name_loop.body, IteratorSliceIter.next_cons, hne', push]
  | true =>
    by_cases ge : 97 ≤ b.val
    · by_cases le : b.val ≤ 122
      · exact (notup ⟨rfl, ge, le⟩).elim
      · have le' : ¬ b ≤ (⟨122, by decide⟩ : Std.U8) := le
        simp [name.Text.json_name_loop.body, IteratorSliceIter.next_cons, hne', le', push]
    · have ge' : ¬ b ≥ (⟨97, by decide⟩ : Std.U8) := ge
      simp [name.Text.json_name_loop.body, IteratorSliceIter.next_cons, hne', ge', push]

theorem json_loop_runs (xs : List Std.U8) (word : alloc.vec.Vec Std.U8) (upper : Bool)
    (fits : word.val.length + xs.length < UScalarTy.Usize.size) :
    ∃ steps out, steps ≤ xs.length + 1 ∧
      Runs (fun (st : core.slice.iter.Iter Std.U8 × alloc.vec.Vec Std.U8 × Bool) =>
        name.Text.json_name_loop.body st.1 st.2.1 st.2.2)
        (⟨xs⟩, word, upper) steps (.ok out) ∧
      ∃ suffix, JsonBytes upper xs suffix ∧ out.val = word.val ++ suffix := by
  induction xs generalizing word upper with
  | nil =>
    refine ⟨1, word, by simp, .done ?_, [], .nil _, by simp⟩
    simp [name.Text.json_name_loop.body, IteratorSliceIter.next_nil]
  | cons b rest ih =>
    by_cases under : b.val = 95
    · have fits' : word.val.length + rest.length < UScalarTy.Usize.size := by
        have h := fits
        simp only [List.length_cons] at h
        omega
      obtain ⟨steps, out, bound, run, suffix, spec, outv⟩ := ih word true fits'
      have step := json_body_underscore b rest word upper under
      refine ⟨steps + 1, out, by simpa using Nat.succ_le_succ bound, .cont step run,
        suffix, .underscore under spec, outv⟩
    · have fits' : word.val.length + 1 + rest.length < UScalarTy.Usize.size := by
        have h := fits
        simp only [List.length_cons] at h
        omega
      by_cases up : upper = true ∧ 97 ≤ b.val ∧ b.val ≤ 122
      · have hup : upper = true := up.1
        subst hup
        have pushSafe : word.val.length + 1 < UScalarTy.Usize.size := by
          have h := fits
          simp only [List.length_cons] at h
          omega
        let byte : Std.U8 := sub32 b
        let word' : alloc.vec.Vec Std.U8 := ⟨word.val ++ [byte], by
          rw [List.length_append, List.length_singleton]
          exact pushSafe⟩
        have push : word.push byte = Result.ok word' := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
        obtain ⟨steps, out, bound, run, suffix, spec, outv⟩ := ih word' false (by
          simp only [word', List.length_append, List.length_cons, List.length_nil]
          exact fits')
        have step := json_body_upper b rest word word' under up.2.1 up.2.2 push
        refine ⟨steps + 1, out, by simpa using Nat.succ_le_succ bound, .cont step run,
          byte :: suffix, .upper under up.2.1 up.2.2 spec, ?_⟩
        rw [outv]
        change word'.val ++ suffix = word.val ++ (byte :: suffix)
        simp [word']
      · have pushSafe : word.val.length + 1 < UScalarTy.Usize.size := by
          have h := fits
          simp only [List.length_cons] at h
          omega
        let word' : alloc.vec.Vec Std.U8 := ⟨word.val ++ [b], by
          rw [List.length_append, List.length_singleton]
          exact pushSafe⟩
        have push : word.push b = Result.ok word' := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
        obtain ⟨steps, out, bound, run, suffix, spec, outv⟩ := ih word' false (by
          simp only [word', List.length_append, List.length_cons, List.length_nil]
          exact fits')
        have notupper : ¬ (upper = true ∧ 97 ≤ b.val ∧ b.val ≤ 122) := by
          intro h; exact up h
        have step := json_body_plain b rest word word' upper under notupper push
        refine ⟨steps + 1, out, by simpa using Nat.succ_le_succ bound, .cont step run,
          b :: suffix, .plain under notupper spec, ?_⟩
        rw [outv]
        change word'.val ++ suffix = word.val ++ (b :: suffix)
        simp [word']

theorem json_name_total (t : name.Text) :
    ∃ out, name.Text.json_name t = .ok out ∧ JsonNameMeaning t out := by
  obtain ⟨steps, out, bound, run, suffix, spec, outv⟩ :=
    json_loop_runs t.val (alloc.vec.Vec.new Std.U8) false (by simpa using t.bound)
  have loopEq : name.Text.json_name_loop ⟨t.val⟩ (alloc.vec.Vec.new Std.U8) false = .ok out := by
    unfold name.Text.json_name_loop
    exact run.iterate_eq bound
  have eq : name.Text.json_name t = .ok out := by
    unfold name.Text.json_name
    have hab : name.Text.as_bytes t = .ok t := rfl
    have hiter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter t =
        .ok ⟨t.val⟩ := rfl
    simp only [hab, hiter, bind_ok, loopEq, bind_ok]
  refine ⟨out, eq, ?_⟩
  have same : out.val = suffix := by simpa using outv
  show JsonBytes false t.val out.val
  rw [same]; exact spec

theorem json_name_exact (t out : name.Text) :
    name.Text.json_name t = .ok out ↔ JsonNameMeaning t out := by
  obtain ⟨actual, eq, spec⟩ := json_name_total t
  rw [eq]
  constructor
  · intro same
    injection same with same
    exact same ▸ spec
  · intro other
    apply congrArg Result.ok
    exact Slice.val_inj (JsonBytes.unique spec other)

-- ---------------------------------------------------------------------------
-- Feature settings and inheritance.

def SettingMeaning (record : descriptor.record.Record) (field : Std.U32)
    (yes no : Std.U64) (inherited : Bool) (result : Answer Bool) : Prop :=
  match (AuthzProof.Record.Integers record.fields.val field).getLast? with
  | none => result = .Ok inherited
  | some n =>
    if n = yes then result = .Ok true
    else if n = no then result = .Ok false
    else result = .Err .InvalidFeature

theorem setting_total (record : descriptor.record.Record) (field : Std.U32)
    (yes no : Std.U64) (inherited : Bool) :
    ∃ result, descriptor.schema.fields.setting record field yes no inherited = .ok result ∧
      SettingMeaning record field yes no inherited result := by
  have hint := AuthzProof.Record.integer_total record field
  unfold descriptor.schema.fields.setting
  simp only [hint, bind_ok]
  cases hlast : (AuthzProof.Record.Integers record.fields.val field).getLast? with
  | none =>
    dsimp only
    refine ⟨.Ok inherited, rfl, ?_⟩
    unfold SettingMeaning
    rw [hlast]
  | some n =>
    dsimp only
    by_cases hy : n = yes
    · refine ⟨.Ok true, ?_, ?_⟩
      · rw [ite_eq_left hy]
      · unfold SettingMeaning; rw [hlast]; dsimp only; rw [ite_eq_left hy]
    · by_cases hn : n = no
      · refine ⟨.Ok false, ?_, ?_⟩
        · rw [ite_eq_right hy, ite_eq_left hn]
        · unfold SettingMeaning; rw [hlast]; dsimp only; rw [ite_eq_right hy, ite_eq_left hn]
      · refine ⟨.Err .InvalidFeature, ?_, ?_⟩
        · rw [ite_eq_right hy, ite_eq_right hn]
        · unfold SettingMeaning; rw [hlast]; dsimp only; rw [ite_eq_right hy, ite_eq_right hn]

theorem setting_meaning_unique {record : descriptor.record.Record} {field : Std.U32}
    {yes no : Std.U64} {inherited : Bool} {a b : Answer Bool}
    (left : SettingMeaning record field yes no inherited a)
    (right : SettingMeaning record field yes no inherited b) : a = b := by
  unfold SettingMeaning at left right
  cases hlast : (AuthzProof.Record.Integers record.fields.val field).getLast? with
  | none =>
    rw [hlast] at left right
    dsimp only at left right
    exact left.trans right.symm
  | some n =>
    rw [hlast] at left right
    dsimp only at left right
    by_cases hy : n = yes
    · rw [ite_eq_left hy] at left right; exact left.trans right.symm
    · rw [ite_eq_right hy] at left right
      by_cases hn : n = no
      · rw [ite_eq_left hn] at left right; exact left.trans right.symm
      · rw [ite_eq_right hn] at left right; exact left.trans right.symm

theorem setting_exact (record : descriptor.record.Record) (field : Std.U32)
    (yes no : Std.U64) (inherited : Bool) (result : Answer Bool) :
    descriptor.schema.fields.setting record field yes no inherited = .ok result ↔
      SettingMeaning record field yes no inherited result := by
  obtain ⟨actual, eq, spec⟩ := setting_total record field yes no inherited
  rw [eq, Result.ok.injEq]
  constructor
  · intro same; exact same ▸ spec
  · intro other; exact setting_meaning_unique spec other




-- ---------------------------------------------------------------------------
-- Compositional exactness for generated answer-branch sequences.

private def genBind {α β : Type} (f : Result (Answer α))
    (g : α → Result (Answer β)) : Result (Answer β) :=
  match f with
  | .ok (.Ok x) => g x
  | .ok (.Err e) => .ok (.Err e)
  | .fail e => .fail e
  | .exhausted => .exhausted

private theorem answer_bind_eq {α β : Type} (f : Result (Answer α))
    (g : α → Result (Answer β)) :
    (do
      let r ← f
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => g val
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β
          (core.convert.FromSame descriptor.RegistrationError) residual) = genBind f g := by
  cases f with
  | ok r =>
    cases r with
    | Ok x =>
      simp [genBind, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    | Err e =>
      simp [genBind, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok]
  | fail e => rfl
  | exhausted => rfl

private theorem Bind.ok_iff {α β : Type} (P : Rel α) (Q : α → Rel β) (b : β) :
    Bind P Q (.Ok b) ↔ ∃ a, P (.Ok a) ∧ Q a (.Ok b) := Iff.rfl

private theorem Bind.err_iff {α β : Type} (P : Rel α) (Q : α → Rel β) (e : descriptor.RegistrationError) :
    Bind P Q (.Err e) ↔ P (.Err e) ∨ ∃ a, P (.Ok a) ∧ Q a (.Err e) := Iff.rfl

private theorem genBind_exact {α β : Type} {f : Result (Answer α)}
    {g : α → Result (Answer β)} {Mf : Rel α} {Mg : α → Rel β}
    (hf : ∀ a, f = .ok a ↔ Mf a)
    (hu : ∀ a b, Mf a → Mf b → a = b)
    (hg : ∀ x a, g x = .ok a ↔ Mg x a)
    (z : Answer β) :
    genBind f g = .ok z ↔ Bind Mf Mg z := by
  cases f with
  | fail e =>
    constructor
    · intro h; cases h
    · intro hb
      cases z with
      | Ok b =>
        rw [Bind.ok_iff] at hb
        rcases hb with ⟨x, hx, _⟩
        cases (hf (.Ok x)).mpr hx
      | Err eb =>
        rw [Bind.err_iff] at hb
        rcases hb with hpe | ⟨x, hx, _⟩
        · cases (hf (.Err eb)).mpr hpe
        · cases (hf (.Ok x)).mpr hx
  | exhausted =>
    constructor
    · intro h; cases h
    · intro hb
      cases z with
      | Ok b =>
        rw [Bind.ok_iff] at hb
        rcases hb with ⟨x, hx, _⟩
        cases (hf (.Ok x)).mpr hx
      | Err eb =>
        rw [Bind.err_iff] at hb
        rcases hb with hpe | ⟨x, hx, _⟩
        · cases (hf (.Err eb)).mpr hpe
        · cases (hf (.Ok x)).mpr hx
  | ok r =>
    cases r with
    | Ok x =>
      cases z with
      | Ok b =>
        simp only [genBind]
        rw [Bind.ok_iff]
        constructor
        · intro h
          exact ⟨x, (hf (.Ok x)).mp rfl, (hg x (.Ok b)).mp h⟩
        · rintro ⟨y, hy, hgy⟩
          have hyx : y = x := core.result.Result.Ok.inj (hu _ _ hy ((hf (.Ok x)).mp rfl))
          subst y
          exact (hg x (.Ok b)).mpr hgy
      | Err ez =>
        simp only [genBind]
        rw [Bind.err_iff]
        constructor
        · intro h
          exact Or.inr ⟨x, (hf (.Ok x)).mp rfl, (hg x (.Err ez)).mp h⟩
        · intro h
          rcases h with hpe | ⟨y, hy, hgy⟩
          · cases hu _ _ ((hf (.Ok x)).mp rfl) hpe
          · have hyx : y = x := core.result.Result.Ok.inj (hu _ _ hy ((hf (.Ok x)).mp rfl))
            subst y
            exact (hg x (.Err ez)).mpr hgy
    | Err e =>
      cases z with
      | Ok b =>
        simp only [genBind]
        rw [Bind.ok_iff]
        constructor
        · intro h
          injection h with h1
          cases h1
        · rintro ⟨y, hy, _⟩
          cases hu _ _ ((hf (.Err e)).mp rfl) hy
      | Err ez =>
        simp only [genBind]
        rw [Bind.err_iff]
        constructor
        · intro h
          rw [Result.ok.injEq, core.result.Result.Err.injEq] at h
          cases h
          exact Or.inl ((hf (.Err e)).mp rfl)
        · intro h
          rcases h with hpe | ⟨y, hy, _⟩
          · have he : e = ez := core.result.Result.Err.inj
              (hu _ _ ((hf (.Err e)).mp rfl) hpe)
            rw [he]
          · cases hu _ _ ((hf (.Err e)).mp rfl) hy

private theorem genBind_total {α β : Type} {f : Result (Answer α)}
    {g : α → Result (Answer β)} {Mf : Rel α} {Mg : α → Rel β}
    (hfT : ∃ a, f = .ok a ∧ Mf a)
    (hgT : ∀ x, ∃ b, g x = .ok b ∧ Mg x b) :
    ∃ z, genBind f g = .ok z ∧ Bind Mf Mg z := by
  obtain ⟨a, feq, ha⟩ := hfT
  cases a with
  | Ok x =>
    obtain ⟨b, geq, hb⟩ := hgT x
    cases b with
    | Ok y =>
      refine ⟨.Ok y, ?_, ?_⟩
      · rw [feq]; simp [genBind, geq]
      · rw [Bind.ok_iff]; exact ⟨x, ha, hb⟩
    | Err e =>
      refine ⟨.Err e, ?_, ?_⟩
      · rw [feq]; simp [genBind, geq]
      · rw [Bind.err_iff]; exact Or.inr ⟨x, ha, hb⟩
  | Err e =>
    refine ⟨.Err e, ?_, ?_⟩
    · rw [feq]; rfl
    · rw [Bind.err_iff]; exact Or.inl ha

-- ---------------------------------------------------------------------------
-- Features.inherit and Features.file.

abbrev tag1 : Std.U32 := ⟨1, by decide⟩
abbrev tag2 : Std.U32 := ⟨2, by decide⟩
abbrev tag3 : Std.U32 := ⟨3, by decide⟩
abbrev tag4 : Std.U32 := ⟨4, by decide⟩
abbrev tag5 : Std.U32 := ⟨5, by decide⟩
abbrev tag6 : Std.U32 := ⟨6, by decide⟩
abbrev tag7 : Std.U32 := ⟨7, by decide⟩
abbrev tag8 : Std.U32 := ⟨8, by decide⟩
abbrev tag9 : Std.U32 := ⟨9, by decide⟩
abbrev tag10 : Std.U32 := ⟨10, by decide⟩
abbrev tag11 : Std.U32 := ⟨11, by decide⟩
abbrev tag12 : Std.U32 := ⟨12, by decide⟩
abbrev tag14 : Std.U32 := ⟨14, by decide⟩
abbrev tag15 : Std.U32 := ⟨15, by decide⟩
abbrev tag17 : Std.U32 := ⟨17, by decide⟩
abbrev tag21 : Std.U32 := ⟨21, by decide⟩
abbrev tag50 : Std.U32 := ⟨50, by decide⟩

abbrev u64 (n : Nat) (h : n < UScalarTy.U64.size := by decide) : Std.U64 := ⟨n, h⟩

def InheritSettings (self : descriptor.schema.fields.Features)
    (values : descriptor.record.Record) : Rel descriptor.schema.fields.Features :=
  Bind (SettingMeaning values tag3 (u64 1) (u64 2) true) (fun _ =>
    Bind (SettingMeaning values tag6 (u64 1) (u64 2) true) (fun _ =>
      Bind (SettingMeaning values tag1 (u64 1) (u64 2) self.explicit) (fun ex =>
        Bind (SettingMeaning values tag2 (u64 2) (u64 1) self.closed) (fun cl =>
          Bind (SettingMeaning values tag4 (u64 2) (u64 3) self.verify_utf8) (fun vu =>
            Bind (SettingMeaning values tag5 (u64 2) (u64 1) self.delimited) (fun de =>
              Pure { explicit := ex, closed := cl, verify_utf8 := vu, delimited := de }))))))

def InheritMeaning (self : descriptor.schema.fields.Features)
    (options : descriptor.record.Record) (tag : Std.U32) : Rel descriptor.schema.fields.Features :=
  Bind (fun r => AuthzProof.ClientGatewayLaws.RecordMerged.Meaning options tag r)
    (fun values =>
      match (AuthzProof.Record.Integers values.fields.val tag1).getLast? with
      | some n => if n = u64 3 then Fail .UnsupportedProto2 else InheritSettings self values
      | none => InheritSettings self values)

def FeaturesFileMeaning (options : descriptor.record.Record) (proto3 : Bool) :
    Rel descriptor.schema.fields.Features :=
  let base : descriptor.schema.fields.Features :=
    { explicit := Bool.not proto3, closed := false, verify_utf8 := true, delimited := false }
  InheritMeaning base options tag50

theorem setting_bind_total (record : descriptor.record.Record) (field : Std.U32)
    (yes no : Std.U64) (inherited : Bool) :
    ∃ b, descriptor.schema.fields.setting record field yes no inherited = .ok b ∧
      SettingMeaning record field yes no inherited b :=
  setting_total record field yes no inherited

theorem pure_unique {α : Type} {x : α} {a b : Answer α} (ha : Pure x a) (hb : Pure x b) : a = b := by
  unfold Pure at ha hb
  exact ha.trans hb.symm

theorem setting_bind_exact (record : descriptor.record.Record) (field : Std.U32)
    (yes no : Std.U64) (inherited : Bool) :
    ∀ r, descriptor.schema.fields.setting record field yes no inherited = .ok r ↔
      SettingMeaning record field yes no inherited r :=
  setting_exact record field yes no inherited

theorem recordMerged_meaning_unique {options : descriptor.record.Record} {tag : Std.U32}
    {a b : Answer descriptor.record.Record}
    (room : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes options.fields.val < UScalarTy.Usize.size)
    (left : AuthzProof.ClientGatewayLaws.RecordMerged.Meaning options tag a)
    (right : AuthzProof.ClientGatewayLaws.RecordMerged.Meaning options tag b) : a = b := by
  have ha := (AuthzProof.ClientGatewayLaws.RecordMerged.exact options tag a room).mpr left
  have hb := (AuthzProof.ClientGatewayLaws.RecordMerged.exact options tag b room).mpr right
  exact Result.ok.inj (ha.symm.trans hb)

def InheritAfterMerged (self : descriptor.schema.fields.Features)
    (values : descriptor.record.Record) : Rel descriptor.schema.fields.Features :=
  match (AuthzProof.Record.Integers values.fields.val tag1).getLast? with
  | some n => if n = u64 3 then Fail .UnsupportedProto2 else InheritSettings self values
  | none => InheritSettings self values

private theorem settings_err3 (self : descriptor.schema.fields.Features)
    (values : descriptor.record.Record) (e : descriptor.RegistrationError)
    (h3 : SettingMeaning values tag3 (u64 1) (u64 2) true (.Err e)) :
    InheritSettings self values (.Err e) := by
  unfold InheritSettings
  rw [Bind.err_iff]; exact Or.inl h3

private theorem settings_err6 (self : descriptor.schema.fields.Features)
    (values : descriptor.record.Record) (e : descriptor.RegistrationError) (b3 : Bool)
    (h3 : SettingMeaning values tag3 (u64 1) (u64 2) true (.Ok b3))
    (h6 : SettingMeaning values tag6 (u64 1) (u64 2) true (.Err e)) :
    InheritSettings self values (.Err e) := by
  unfold InheritSettings
  rw [Bind.err_iff]
  exact Or.inr ⟨b3, h3, by rw [Bind.err_iff]; exact Or.inl h6⟩

private theorem settings_err1 (self : descriptor.schema.fields.Features)
    (values : descriptor.record.Record) (e : descriptor.RegistrationError) (b3 b6 : Bool)
    (h3 : SettingMeaning values tag3 (u64 1) (u64 2) true (.Ok b3))
    (h6 : SettingMeaning values tag6 (u64 1) (u64 2) true (.Ok b6))
    (h1 : SettingMeaning values tag1 (u64 1) (u64 2) self.explicit (.Err e)) :
    InheritSettings self values (.Err e) := by
  unfold InheritSettings
  rw [Bind.err_iff]
  refine Or.inr ⟨b3, h3, ?_⟩
  rw [Bind.err_iff]
  exact Or.inr ⟨b6, h6, by rw [Bind.err_iff]; exact Or.inl h1⟩

private theorem settings_err2 (self : descriptor.schema.fields.Features)
    (values : descriptor.record.Record) (e : descriptor.RegistrationError) (b3 b6 : Bool) (ex : Bool)
    (h3 : SettingMeaning values tag3 (u64 1) (u64 2) true (.Ok b3))
    (h6 : SettingMeaning values tag6 (u64 1) (u64 2) true (.Ok b6))
    (h1 : SettingMeaning values tag1 (u64 1) (u64 2) self.explicit (.Ok ex))
    (h2 : SettingMeaning values tag2 (u64 2) (u64 1) self.closed (.Err e)) :
    InheritSettings self values (.Err e) := by
  unfold InheritSettings
  rw [Bind.err_iff]
  refine Or.inr ⟨b3, h3, ?_⟩
  rw [Bind.err_iff]
  refine Or.inr ⟨b6, h6, ?_⟩
  rw [Bind.err_iff]
  refine Or.inr ⟨ex, h1, ?_⟩
  rw [Bind.err_iff]
  exact Or.inl h2

private theorem settings_err4 (self : descriptor.schema.fields.Features)
    (values : descriptor.record.Record) (e : descriptor.RegistrationError)
    (b3 b6 ex cl : Bool)
    (h3 : SettingMeaning values tag3 (u64 1) (u64 2) true (.Ok b3))
    (h6 : SettingMeaning values tag6 (u64 1) (u64 2) true (.Ok b6))
    (h1 : SettingMeaning values tag1 (u64 1) (u64 2) self.explicit (.Ok ex))
    (h2 : SettingMeaning values tag2 (u64 2) (u64 1) self.closed (.Ok cl))
    (h4 : SettingMeaning values tag4 (u64 2) (u64 3) self.verify_utf8 (.Err e)) :
    InheritSettings self values (.Err e) := by
  unfold InheritSettings
  rw [Bind.err_iff]; refine Or.inr ⟨b3, h3, ?_⟩
  rw [Bind.err_iff]; refine Or.inr ⟨b6, h6, ?_⟩
  rw [Bind.err_iff]; refine Or.inr ⟨ex, h1, ?_⟩
  rw [Bind.err_iff]; refine Or.inr ⟨cl, h2, ?_⟩
  rw [Bind.err_iff]; exact Or.inl h4

private theorem settings_err5 (self : descriptor.schema.fields.Features)
    (values : descriptor.record.Record) (e : descriptor.RegistrationError)
    (b3 b6 ex cl vu : Bool)
    (h3 : SettingMeaning values tag3 (u64 1) (u64 2) true (.Ok b3))
    (h6 : SettingMeaning values tag6 (u64 1) (u64 2) true (.Ok b6))
    (h1 : SettingMeaning values tag1 (u64 1) (u64 2) self.explicit (.Ok ex))
    (h2 : SettingMeaning values tag2 (u64 2) (u64 1) self.closed (.Ok cl))
    (h4 : SettingMeaning values tag4 (u64 2) (u64 3) self.verify_utf8 (.Ok vu))
    (h5 : SettingMeaning values tag5 (u64 2) (u64 1) self.delimited (.Err e)) :
    InheritSettings self values (.Err e) := by
  unfold InheritSettings
  rw [Bind.err_iff]; refine Or.inr ⟨b3, h3, ?_⟩
  rw [Bind.err_iff]; refine Or.inr ⟨b6, h6, ?_⟩
  rw [Bind.err_iff]; refine Or.inr ⟨ex, h1, ?_⟩
  rw [Bind.err_iff]; refine Or.inr ⟨cl, h2, ?_⟩
  rw [Bind.err_iff]; refine Or.inr ⟨vu, h4, ?_⟩
  rw [Bind.err_iff]; exact Or.inl h5

private theorem settings_ok (self : descriptor.schema.fields.Features)
    (values : descriptor.record.Record) (b3 b6 ex cl vu de : Bool)
    (h3 : SettingMeaning values tag3 (u64 1) (u64 2) true (.Ok b3))
    (h6 : SettingMeaning values tag6 (u64 1) (u64 2) true (.Ok b6))
    (h1 : SettingMeaning values tag1 (u64 1) (u64 2) self.explicit (.Ok ex))
    (h2 : SettingMeaning values tag2 (u64 2) (u64 1) self.closed (.Ok cl))
    (h4 : SettingMeaning values tag4 (u64 2) (u64 3) self.verify_utf8 (.Ok vu))
    (h5 : SettingMeaning values tag5 (u64 2) (u64 1) self.delimited (.Ok de)) :
    InheritSettings self values
      (.Ok { explicit := ex, closed := cl, verify_utf8 := vu, delimited := de }) := by
  unfold InheritSettings
  simp only [Bind, Pure]
  exact ⟨b3, h3, b6, h6, ex, h1, cl, h2, vu, h4, de, h5, rfl⟩

theorem inheritSettings_unique (self : descriptor.schema.fields.Features)
    (values : descriptor.record.Record) :
    ∀ a b, InheritSettings self values a → InheritSettings self values b → a = b := by
  unfold InheritSettings
  intro a b ha hb
  refine Bind.unique ?_ ?_ a b ha hb
  · intro x y hx hy; exact setting_meaning_unique hx hy
  · intro b3 x y hx hy
    refine Bind.unique ?_ ?_ x y hx hy
    · intro x y hx hy; exact setting_meaning_unique hx hy
    · intro b6 x y hx hy
      refine Bind.unique ?_ ?_ x y hx hy
      · intro x y hx hy; exact setting_meaning_unique hx hy
      · intro ex x y hx hy
        refine Bind.unique ?_ ?_ x y hx hy
        · intro x y hx hy; exact setting_meaning_unique hx hy
        · intro cl x y hx hy
          refine Bind.unique ?_ ?_ x y hx hy
          · intro x y hx hy; exact setting_meaning_unique hx hy
          · intro vu x y hx hy
            refine Bind.unique ?_ ?_ x y hx hy
            · intro x y hx hy; exact setting_meaning_unique hx hy
            · intro de x y hx hy
              exact pure_unique hx hy

theorem inheritMeaning_unique (self : descriptor.schema.fields.Features)
    (options : descriptor.record.Record) (tag : Std.U32)
    (room : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes options.fields.val < UScalarTy.Usize.size) :
    ∀ a b, InheritMeaning self options tag a → InheritMeaning self options tag b → a = b := by
  unfold InheritMeaning
  intro a b ha hb
  refine Bind.unique
    (fun x y hx hy => recordMerged_meaning_unique room hx hy) ?_ a b ha hb
  intro values x y hx hy
  unfold InheritAfterMerged at hx hy
  cases hlast : (AuthzProof.Record.Integers values.fields.val tag1).getLast? with
  | none =>
    rw [hlast] at hx hy; dsimp only at hx hy
    exact inheritSettings_unique self values _ _ hx hy
  | some n =>
    rw [hlast] at hx hy; dsimp only at hx hy
    by_cases h3 : n = u64 3
    · rw [h3, ite_eq_left rfl] at hx hy
      unfold Fail at hx hy; exact hx.trans hy.symm
    · rw [ite_eq_right h3] at hx hy
      exact inheritSettings_unique self values _ _ hx hy


private theorem check_none_false :
    (match (none : Option Std.U64) with
      | none => Result.ok false
      | some i => match i with
                  | (UScalar.mk (3) _) => Result.ok true
                  | _ => Result.ok false) = Result.ok false := rfl

private theorem check_some_iff (n : Std.U64) :
    (match (some n : Option Std.U64) with
      | none => Result.ok false
      | some i => match i with
                  | (UScalar.mk (3) _) => Result.ok true
                  | _ => Result.ok false) =
    if n = u64 3 then Result.ok true else Result.ok false := by
  obtain ⟨v, hv⟩ := n
  by_cases h3 : v = 3
  · subst v
    rfl
  · have hne : (⟨v, hv⟩ : Std.U64) ≠ u64 3 := by
      intro h; exact h3 (congrArg UScalar.val h)
    rw [ite_eq_right hne]
    change (match (⟨v, hv⟩ : Std.U64) with
      | (UScalar.mk (3) _) => Result.ok true
      | _ => Result.ok false) = Result.ok false
    split
    · rename_i hpat
      exact (h3 (congrArg UScalar.val hpat)).elim
    · rfl

private theorem check_some_of_eq (n : Std.U64) (h : n = u64 3) :
    (match (some n : Option Std.U64) with
      | none => Result.ok false
      | some i => match i with
                  | (UScalar.mk (3) _) => Result.ok true
                  | _ => Result.ok false) = Result.ok true := by
  rw [check_some_iff n, ite_eq_left h]

private theorem check_some_of_ne (n : Std.U64) (h : n ≠ u64 3) :
    (match (some n : Option Std.U64) with
      | none => Result.ok false
      | some i => match i with
                  | (UScalar.mk (3) _) => Result.ok true
                  | _ => Result.ok false) = Result.ok false := by
  rw [check_some_iff n, ite_eq_right h]

def CheckBranch (α : Type) (last : Option Std.U64) (X Y : α) : α :=
  match last with
    | none => X
    | some i => match i with
                | (UScalar.mk (3) _) => Y
                | _ => X

private theorem check_branch_false {α : Type} (last : Option Std.U64) (X Y : α)
    (hnot : last ≠ some (u64 3)) :
    CheckBranch α last X Y = X := by
  cases last with
  | none => rfl
  | some n =>
    obtain ⟨v, hv⟩ := n
    have hne : v ≠ 3 := by
      intro h3
      apply hnot
      have hn : (⟨v, hv⟩ : Std.U64) = u64 3 := UScalar.val_inj h3
      rw [hn]
    unfold CheckBranch
    dsimp only
    split
    · rename_i hpat
      exact (hne (congrArg UScalar.val hpat)).elim
    · rfl

set_option maxHeartbeats 4000000 in
private theorem inherit_after_check (self : descriptor.schema.fields.Features)
    (options : descriptor.record.Record) (tag : Std.U32)
    (values : descriptor.record.Record) (last : Option Std.U64)
    (meq : descriptor.record.Record.merged options tag = Result.ok (.Ok values))
    (ieq : descriptor.record.Record.integer values tag1 = Result.ok last)
    (hnot : last ≠ some (u64 3)) :
    ∃ r, descriptor.schema.fields.Features.inherit self options tag = .ok r ∧
      InheritSettings self values r := by
  obtain ⟨r3, eq3, m3⟩ := setting_total values tag3 (u64 1) (u64 2) true
  obtain ⟨r6, eq6, m6⟩ := setting_total values tag6 (u64 1) (u64 2) true
  obtain ⟨r1, eq1, m1⟩ := setting_total values tag1 (u64 1) (u64 2) self.explicit
  obtain ⟨r2, eq2, m2⟩ := setting_total values tag2 (u64 2) (u64 1) self.closed
  obtain ⟨r4, eq4, m4⟩ := setting_total values tag4 (u64 2) (u64 3) self.verify_utf8
  obtain ⟨r5, eq5, m5⟩ := setting_total values tag5 (u64 2) (u64 1) self.delimited
  cases r3 with
  | Err e =>
    refine ⟨.Err e, ?_, settings_err3 self values e m3⟩
    simp [descriptor.schema.fields.Features.inherit, meq, ieq,
    eq3, eq6, eq1, eq2, eq4, eq5, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]
    change CheckBranch (Result (Answer descriptor.schema.fields.Features)) last
      (Result.ok (.Err e)) (Result.ok (.Err .UnsupportedProto2)) = Result.ok (.Err e)
    exact check_branch_false last _ _ hnot
  | Ok b3 =>
    cases r6 with
    | Err e =>
      refine ⟨.Err e, ?_, settings_err6 self values e b3 m3 m6⟩
      simp [descriptor.schema.fields.Features.inherit, meq, ieq,
      eq3, eq6, eq1, eq2, eq4, eq5, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame]
      change CheckBranch (Result (Answer descriptor.schema.fields.Features)) last
        (Result.ok (.Err e)) (Result.ok (.Err .UnsupportedProto2)) = Result.ok (.Err e)
      exact check_branch_false last _ _ hnot
    | Ok b6 =>
      cases r1 with
      | Err e =>
        refine ⟨.Err e, ?_, settings_err1 self values e b3 b6 m3 m6 m1⟩
        simp [descriptor.schema.fields.Features.inherit, meq, ieq,
        eq3, eq6, eq1, eq2, eq4, eq5, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]
        change CheckBranch (Result (Answer descriptor.schema.fields.Features)) last
          (Result.ok (.Err e)) (Result.ok (.Err .UnsupportedProto2)) = Result.ok (.Err e)
        exact check_branch_false last _ _ hnot
      | Ok ex =>
        cases r2 with
        | Err e =>
          refine ⟨.Err e, ?_, settings_err2 self values e b3 b6 ex m3 m6 m1 m2⟩
          simp [descriptor.schema.fields.Features.inherit, meq, ieq,
          eq3, eq6, eq1, eq2, eq4, eq5, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame]
          change CheckBranch (Result (Answer descriptor.schema.fields.Features)) last
            (Result.ok (.Err e)) (Result.ok (.Err .UnsupportedProto2)) = Result.ok (.Err e)
          exact check_branch_false last _ _ hnot
        | Ok cl =>
          cases r4 with
          | Err e =>
            refine ⟨.Err e, ?_, settings_err4 self values e b3 b6 ex cl m3 m6 m1 m2 m4⟩
            simp [descriptor.schema.fields.Features.inherit, meq, ieq,
            eq3, eq6, eq1, eq2, eq4, eq5, bind_ok,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame]
            change CheckBranch (Result (Answer descriptor.schema.fields.Features)) last
              (Result.ok (.Err e)) (Result.ok (.Err .UnsupportedProto2)) = Result.ok (.Err e)
            exact check_branch_false last _ _ hnot
          | Ok vu =>
            cases r5 with
            | Err e =>
              refine ⟨.Err e, ?_,
                settings_err5 self values e b3 b6 ex cl vu m3 m6 m1 m2 m4 m5⟩
              simp [descriptor.schema.fields.Features.inherit, meq, ieq,
              eq3, eq6, eq1, eq2, eq4, eq5, bind_ok,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame]
              change CheckBranch (Result (Answer descriptor.schema.fields.Features)) last
                (Result.ok (.Err e)) (Result.ok (.Err .UnsupportedProto2)) = Result.ok (.Err e)
              exact check_branch_false last _ _ hnot
            | Ok de =>
              refine ⟨.Ok { explicit := ex, closed := cl, verify_utf8 := vu, delimited := de },
                ?_, settings_ok self values b3 b6 ex cl vu de m3 m6 m1 m2 m4 m5⟩
              simp [descriptor.schema.fields.Features.inherit, meq, ieq,
              eq3, eq6, eq1, eq2, eq4, eq5, bind_ok,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame]
              change CheckBranch (Result (Answer descriptor.schema.fields.Features)) last
                (Result.ok (.Ok { explicit := ex, closed := cl, verify_utf8 := vu, delimited := de }))
                (Result.ok (.Err .UnsupportedProto2)) =
                Result.ok (.Ok { explicit := ex, closed := cl, verify_utf8 := vu, delimited := de })
              exact check_branch_false last _ _ hnot

private theorem integer_eq_last (record : descriptor.record.Record) (field : Std.U32)
    (last : Option Std.U64)
    (h : descriptor.record.Record.integer record field = Result.ok last) :
    (AuthzProof.Record.Integers record.fields.val field).getLast? = last := by
  have ht := AuthzProof.Record.integer_total record field
  have both : Result.ok ((AuthzProof.Record.Integers record.fields.val field).getLast?) =
      Result.ok last := ht.symm.trans h
  exact Result.ok.inj both

private theorem inheritAfterMerged_settings_iff (self : descriptor.schema.fields.Features)
    (values : descriptor.record.Record) (last : Option Std.U64)
    (ieq : descriptor.record.Record.integer values tag1 = Result.ok last)
    (hnot : last ≠ some (u64 3)) (r : Answer descriptor.schema.fields.Features) :
    InheritAfterMerged self values r ↔ InheritSettings self values r := by
  unfold InheritAfterMerged
  rw [integer_eq_last values tag1 last ieq]
  cases last with
  | none => rfl
  | some n =>
    have hn : n ≠ u64 3 := by
      intro h; exact hnot (by rw [h])
    dsimp only
    rw [ite_eq_right hn]

theorem inherit_total (self : descriptor.schema.fields.Features)
    (options : descriptor.record.Record) (tag : Std.U32)
    (room : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes options.fields.val < UScalarTy.Usize.size) :
    ∃ r, descriptor.schema.fields.Features.inherit self options tag = .ok r ∧
      InheritMeaning self options tag r := by
  obtain ⟨mres, meq, mspec⟩ :=
    AuthzProof.ClientGatewayLaws.RecordMerged.total options tag room
  unfold descriptor.schema.fields.Features.inherit
  cases mres with
  | Err e =>
    refine ⟨.Err e, ?_, ?_⟩
    · simp [meq, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]
    · unfold InheritMeaning
      rw [Bind.err_iff]
      exact Or.inl mspec
  | Ok values =>
    obtain ⟨last, ieq⟩ : ∃ l, descriptor.record.Record.integer values tag1 = Result.ok l :=
      ⟨(AuthzProof.Record.Integers values.fields.val tag1).getLast?,
        AuthzProof.Record.integer_total values tag1⟩
    cases last with
    | none =>
      have hnot : (none : Option Std.U64) ≠ some (u64 3) := by simp
      obtain ⟨r, eqr, hsettings⟩ :=
        inherit_after_check self options tag values none meq ieq hnot
      refine ⟨r, eqr, ?_⟩
      cases r with
      | Ok f =>
        unfold InheritMeaning
        rw [Bind.ok_iff]
        exact ⟨values, mspec,
          (inheritAfterMerged_settings_iff self values none ieq hnot (.Ok f)).mpr hsettings⟩
      | Err e =>
        unfold InheritMeaning
        rw [Bind.err_iff]
        exact Or.inr ⟨values, mspec,
          (inheritAfterMerged_settings_iff self values none ieq hnot (.Err e)).mpr hsettings⟩
    | some n =>
      by_cases hn : n = u64 3
      · have hcheck : (match some n with
            | none => Result.ok false
            | some i => match i with
                        | (UScalar.mk (3) _) => Result.ok true
                        | _ => Result.ok false) = Result.ok true :=
          check_some_of_eq n hn
        refine ⟨.Err .UnsupportedProto2, ?_, ?_⟩
        · simp [meq, ieq, bind_ok, hn, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame]
        · unfold InheritMeaning
          rw [Bind.err_iff]
          refine Or.inr ⟨values, mspec, ?_⟩
          rw [integer_eq_last values tag1 (some n) ieq]
          dsimp only
          rw [hn]
          rfl
      · have hnot : some n ≠ some (u64 3) := by
          intro h; exact hn (Option.some.inj h)
        obtain ⟨r, eqr, hsettings⟩ :=
          inherit_after_check self options tag values (some n) meq ieq hnot
        refine ⟨r, eqr, ?_⟩
        cases r with
          | Ok f =>
            unfold InheritMeaning
            rw [Bind.ok_iff]
            refine ⟨values, mspec, ?_⟩
            exact (inheritAfterMerged_settings_iff self values (some n) ieq hnot (.Ok f)).mpr hsettings
          | Err e =>
            unfold InheritMeaning
            rw [Bind.err_iff]
            refine Or.inr ⟨values, mspec, ?_⟩
            exact (inheritAfterMerged_settings_iff self values (some n) ieq hnot (.Err e)).mpr hsettings

theorem inherit_exact (self : descriptor.schema.fields.Features)
    (options : descriptor.record.Record) (tag : Std.U32)
    (room : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes options.fields.val < UScalarTy.Usize.size)
    (result : Answer descriptor.schema.fields.Features) :
    descriptor.schema.fields.Features.inherit self options tag = .ok result ↔
      InheritMeaning self options tag result := by
  obtain ⟨actual, eq, spec⟩ := inherit_total self options tag room
  rw [eq, Result.ok.injEq]
  exact ⟨fun same => same ▸ spec,
    fun other => inheritMeaning_unique self options tag room actual result spec other⟩

theorem features_file_total (options : descriptor.record.Record) (proto3 : Bool)
    (room : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes options.fields.val < UScalarTy.Usize.size) :
    ∃ r, descriptor.schema.fields.Features.file options proto3 = .ok r ∧
      FeaturesFileMeaning options proto3 r := by
  unfold descriptor.schema.fields.Features.file FeaturesFileMeaning
  exact inherit_total _ options tag50 room

theorem features_file_exact (options : descriptor.record.Record) (proto3 : Bool)
    (room : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes options.fields.val < UScalarTy.Usize.size)
    (result : Answer descriptor.schema.fields.Features) :
    descriptor.schema.fields.Features.file options proto3 = .ok result ↔
      FeaturesFileMeaning options proto3 result := by
  unfold descriptor.schema.fields.Features.file FeaturesFileMeaning
  exact inherit_exact _ options tag50 room result


-- ---------------------------------------------------------------------------
-- Import indices: index, unpack and import_indices.

theorem varint_meaning_unique {xs : AuthzProof.Varint.Bytes}
    {a b : AuthzProof.Varint.Decoded}
    (left : AuthzProof.Varint.Meaning xs a)
    (right : AuthzProof.Varint.Meaning xs b) : a = b := by
  cases a with
  | Ok p =>
    obtain ⟨aw, av⟩ := p
    cases b with
    | Ok q =>
      obtain ⟨bw, bv⟩ := q
      simp only [AuthzProof.Varint.Meaning] at left right
      have eq := AuthzProof.Varint.Spelling.unique left right
      injection eq with hpair
      injection hpair with hw hv
      exact congrArg core.result.Result.Ok
        (Prod.ext (UScalar.val_inj hw) (UScalar.val_inj hv))
    | Err e =>
      simp only [AuthzProof.Varint.Meaning] at left right
      cases AuthzProof.Varint.Spelling.unique left right
  | Err e =>
    cases b with
    | Ok q =>
      simp only [AuthzProof.Varint.Meaning] at left right
      cases AuthzProof.Varint.Spelling.unique left right
    | Err f =>
      simp only [AuthzProof.Varint.Meaning] at left right
      have eq := AuthzProof.Varint.Spelling.unique left right
      injection eq with he
      subst he
      rfl

def IndexMeaning (n : Std.U64) (count : Std.Usize) : Rel Std.Usize
  | .Ok u => n.val < count.val ∧ u.val = n.val
  | .Err e => count.val ≤ n.val ∧ e = .InvalidImport

theorem indexMeaning_unique {n : Std.U64} {count : Std.Usize}
    {a b : Answer Std.Usize} (left : IndexMeaning n count a)
    (right : IndexMeaning n count b) : a = b := by
  cases a with
  | Ok u =>
    obtain ⟨hlt, hu⟩ := left
    cases b with
    | Ok v =>
      obtain ⟨_, hv⟩ := right
      exact congrArg core.result.Result.Ok (UScalar.val_inj (hu.trans hv.symm))
    | Err e =>
      obtain ⟨hge, _⟩ := right
      omega
  | Err e =>
    obtain ⟨hge, he⟩ := left
    cases b with
    | Ok v =>
      obtain ⟨hlt, _⟩ := right
      omega
    | Err f =>
      obtain ⟨_, hf⟩ := right
      subst he; subst hf; rfl

theorem index_total (n : Std.U64) (count : Std.Usize) :
    ∃ r, descriptor.schema.files.index n count = .ok r ∧ IndexMeaning n count r := by
  have hi : (UScalar.cast .U64 count).val = count.val :=
    UScalar.cast_val_of_bits_le count (by decide : UScalarTy.Usize.bits ≤ UScalarTy.U64.bits)
  by_cases hlt : n.val < count.val
  · have hn : n.val < UScalarTy.Usize.size := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt count.bound)
    let u : Std.Usize := ⟨n.val, hn⟩
    have hcast : UScalar.cast .Usize n = u := by
      have hv := UScalar.cast_val_of_lt n (t := .Usize) hn
      exact UScalar.val_inj hv
    have hnot : ¬ (UScalar.cast .U64 count ≤ n) := by
      change ¬ (UScalar.cast .U64 count).val ≤ n.val
      rw [hi]; omega
    refine ⟨.Ok u, ?_, ⟨hlt, rfl⟩⟩
    unfold descriptor.schema.files.index
    simp only [lift, hcast, bind_ok, hnot, ite_false]
  · have hle : count.val ≤ n.val := Nat.le_of_not_gt hlt
    have hge : UScalar.cast .U64 count ≤ n := by
      change (UScalar.cast .U64 count).val ≤ n.val
      rw [hi]; exact hle
    refine ⟨.Err .InvalidImport, ?_, ⟨hle, rfl⟩⟩
    unfold descriptor.schema.files.index
    simp only [lift, bind_ok, hge, ite_true]

theorem index_exact (n : Std.U64) (count : Std.Usize) (r : Answer Std.Usize) :
    descriptor.schema.files.index n count = .ok r ↔ IndexMeaning n count r := by
  obtain ⟨actual, eq, spec⟩ := index_total n count
  rw [eq, Result.ok.injEq]
  exact ⟨fun same => same ▸ spec, fun other => indexMeaning_unique spec other⟩

private theorem varint_ok_consumption {xs : AuthzProof.Varint.Bytes}
    {width : Std.Usize} {value : Std.U64}
    (h : AuthzProof.Varint.Meaning xs (.Ok (width, value))) :
    0 < width.val ∧ width.val ≤ xs.length := by
  unfold AuthzProof.Varint.Meaning at h
  have hc := AuthzProof.Varint.Spelling.consumption h (by decide)
  exact ⟨hc.1, hc.2.1⟩

inductive Unpacked (count : Std.Usize) :
    List Std.U8 → List Std.Usize → Answer Unit → List Std.Usize → Prop
  | done (idx : List Std.Usize) :
      Unpacked count [] idx (.Ok ()) idx
  | varintError {bs : List Std.U8} {idx : List Std.Usize} {err : wire.Error}
      (nonempty : bs ≠ [])
      (bad : AuthzProof.Varint.Meaning bs (.Err err)) :
      Unpacked count bs idx (.Err .InvalidImport) idx
  | indexError {bs : List Std.U8} {idx : List Std.Usize}
      {width : Std.Usize} {value : Std.U64}
      (word : AuthzProof.Varint.Meaning bs (.Ok (width, value)))
      (bad : IndexMeaning value count (.Err .InvalidImport)) :
      Unpacked count bs idx (.Err .InvalidImport) idx
  | stepOk {bs : List Std.U8} {idx : List Std.Usize}
      {width : Std.Usize} {value : Std.U64} {u : Std.Usize} {out : List Std.Usize}
      (word : AuthzProof.Varint.Meaning bs (.Ok (width, value)))
      (ok : IndexMeaning value count (.Ok u))
      (positive : 0 < width.val) (fits : width.val ≤ bs.length)
      (tail : Unpacked count (bs.drop width.val) (idx ++ [u]) (.Ok ()) out) :
      Unpacked count bs idx (.Ok ()) out
  | stepErr {bs : List Std.U8} {idx : List Std.Usize}
      {width : Std.Usize} {value : Std.U64} {u : Std.Usize}
      {e : descriptor.RegistrationError} {out : List Std.Usize}
      (word : AuthzProof.Varint.Meaning bs (.Ok (width, value)))
      (ok : IndexMeaning value count (.Ok u))
      (positive : 0 < width.val) (fits : width.val ≤ bs.length)
      (tail : Unpacked count (bs.drop width.val) (idx ++ [u]) (.Err e) out) :
      Unpacked count bs idx (.Err e) out

private theorem spelling_err_kind {p : Nat} {xs : List Std.U8} {r : AuthzProof.Varint.Word}
    (h : AuthzProof.Varint.Spelling p xs r) :
    ∀ e, r = .Err e → e = .Truncated ∨ e = .Overflow := by
  induction h with
  | last => intro e he; cases he
  | digit _ _ _ ih => intro e he; cases he
  | truncated =>
    intro e he
    injection he with h'
    subst h'
    exact Or.inl rfl
  | overflow =>
    intro e he
    injection he with h'
    subst h'
    exact Or.inr rfl
  | invalid _ _ _ ih => intro e he; exact ih e he

private theorem varint_meaning_err_kind {xs : List Std.U8} {e : wire.Error}
    (h : AuthzProof.Varint.Meaning xs (.Err e)) :
    e = .Truncated ∨ e = .Overflow := by
  unfold AuthzProof.Varint.Meaning at h
  exact spelling_err_kind h e rfl

private theorem varint_meaning_ne_ok {xs : List Std.U8} {e : wire.Error}
    {width : Std.Usize} {value : Std.U64}
    (bad : AuthzProof.Varint.Meaning xs (.Err e))
    (ok : AuthzProof.Varint.Meaning xs (.Ok (width, value))) : False := by
  have h := varint_meaning_unique bad ok
  cases h

private theorem varint_err_or_ne_ok {xs : List Std.U8}
    {width : Std.Usize} {value : Std.U64}
    (bad : AuthzProof.Varint.Meaning xs (.Err .Truncated) ∨
           AuthzProof.Varint.Meaning xs (.Err .Overflow))
    (ok : AuthzProof.Varint.Meaning xs (.Ok (width, value))) : False := by
  rcases bad with b | b
  · exact varint_meaning_ne_ok b ok
  · exact varint_meaning_ne_ok b ok

private theorem varint_ok_same {xs : List Std.U8}
    {w1 v1 w2 v2} (a : AuthzProof.Varint.Meaning xs (.Ok (w1, v1)))
    (b : AuthzProof.Varint.Meaning xs (.Ok (w2, v2))) : w1 = w2 ∧ v1 = v2 := by
  have h := varint_meaning_unique a b
  injection h with peq
  exact Prod.mk.injEq _ _ _ _ |>.mp peq

private theorem varint_meaning_ok_empty {width : Std.Usize} {value : Std.U64}
    (h : AuthzProof.Varint.Meaning [] (.Ok (width, value))) : False := by
  have hc := varint_ok_consumption h
  simp at hc
  omega

theorem unpacked_unique {count : Std.Usize} {bs : List Std.U8} {idx : List Std.Usize}
    {a b : Answer Unit} {outa outb : List Std.Usize}
    (left : Unpacked count bs idx a outa)
    (right : Unpacked count bs idx b outb) : a = b ∧ outa = outb := by
  have aux : ∀ n, ∀ (bs : List Std.U8) (idx : List Std.Usize)
      (a b : Answer Unit) (outa outb : List Std.Usize),
      bs.length = n → Unpacked count bs idx a outa →
      Unpacked count bs idx b outb → a = b ∧ outa = outb := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro bs idx a b outa outb hlen left right
      cases left with
      | done idx =>
        cases right with
        | done => exact ⟨rfl, rfl⟩
        | varintError nonempty _ => exact (nonempty rfl).elim
        | indexError word _ => exact (varint_meaning_ok_empty word).elim
        | stepOk word _ _ _ _ => exact (varint_meaning_ok_empty word).elim
        | stepErr word _ _ _ _ => exact (varint_meaning_ok_empty word).elim
      | varintError nonempty bad =>
        cases right with
        | done => exact (nonempty rfl).elim
        | varintError _ _ => exact ⟨rfl, rfl⟩
        | indexError word _ => exact (varint_meaning_ne_ok bad word).elim
        | stepOk word _ _ _ _ => exact (varint_meaning_ne_ok bad word).elim
        | stepErr word _ _ _ _ => exact (varint_meaning_ne_ok bad word).elim
      | indexError word bad =>
        cases right with
        | done => exact (varint_meaning_ok_empty word).elim
        | varintError _ bad2 => exact (varint_meaning_ne_ok bad2 word).elim
        | indexError word2 bad2 => exact ⟨rfl, rfl⟩
        | stepOk word2 ok2 _ _ tail2 =>
          obtain ⟨hw, hv⟩ := varint_ok_same word word2
          rw [← hw] at tail2
          rw [← hv] at ok2
          have := indexMeaning_unique bad ok2
          cases this
        | stepErr word2 ok2 _ _ tail2 =>
          obtain ⟨hw, hv⟩ := varint_ok_same word word2
          rw [← hw] at tail2
          rw [← hv] at ok2
          have := indexMeaning_unique bad ok2
          cases this
      | @stepOk bs idx width value u out word ok positive fits tail =>
        cases right with
        | done => exact (varint_meaning_ok_empty word).elim
        | varintError _ bad2 => exact (varint_meaning_ne_ok bad2 word).elim
        | indexError word2 bad2 =>
          obtain ⟨hw, hv⟩ := varint_ok_same word word2
          rw [← hv] at bad2
          have := indexMeaning_unique ok bad2
          cases this
        | stepOk word2 ok2 positive2 fits2 tail2 =>
          obtain ⟨hw, hv⟩ := varint_ok_same word word2
          rw [← hw] at tail2
          rw [← hv] at ok2
          have ueq := core.result.Result.Ok.inj (indexMeaning_unique ok ok2)
          rw [← ueq] at tail2
          have dropLen : (bs.drop width.val).length < n := by
            rw [List.length_drop, hlen]
            have hp := positive
            have hf := fits
            omega
          have pair := ih ((bs.drop width.val).length) dropLen
            (bs.drop width.val) (idx ++ [u]) _ _ _ _ rfl tail tail2
          exact ⟨rfl, pair.2⟩
        | stepErr word2 ok2 _ _ tail2 =>
          obtain ⟨hw, hv⟩ := varint_ok_same word word2
          rw [← hw] at tail2
          rw [← hv] at ok2
          have ueq := core.result.Result.Ok.inj (indexMeaning_unique ok ok2)
          rw [← ueq] at tail2
          have dropLen : (bs.drop width.val).length < n := by
            rw [List.length_drop, hlen]
            have hp := positive
            have hf := fits
            omega
          have pair := ih ((bs.drop width.val).length) dropLen
            (bs.drop width.val) (idx ++ [u]) _ _ _ _ rfl tail tail2
          cases pair.1
      | @stepErr bs idx width value u e2 out2 word ok positive fits tail =>
        cases right with
        | done => exact (varint_meaning_ok_empty word).elim
        | varintError _ bad2 => exact (varint_meaning_ne_ok bad2 word).elim
        | indexError word2 bad2 =>
          obtain ⟨hw, hv⟩ := varint_ok_same word word2
          rw [← hv] at bad2
          have := indexMeaning_unique ok bad2
          cases this
        | stepOk word2 ok2 _ _ tail2 =>
          obtain ⟨hw, hv⟩ := varint_ok_same word word2
          rw [← hw] at tail2
          rw [← hv] at ok2
          have ueq := core.result.Result.Ok.inj (indexMeaning_unique ok ok2)
          rw [← ueq] at tail2
          have dropLen : (bs.drop width.val).length < n := by
            rw [List.length_drop, hlen]
            have hp := positive
            have hf := fits
            omega
          have pair := ih ((bs.drop width.val).length) dropLen
            (bs.drop width.val) (idx ++ [u]) _ _ _ _ rfl tail tail2
          cases pair.1
        | stepErr word2 ok2 _ _ tail2 =>
          obtain ⟨hw, hv⟩ := varint_ok_same word word2
          rw [← hw] at tail2
          rw [← hv] at ok2
          have ueq := core.result.Result.Ok.inj (indexMeaning_unique ok ok2)
          rw [← ueq] at tail2
          have dropLen : (bs.drop width.val).length < n := by
            rw [List.length_drop, hlen]
            have hp := positive
            have hf := fits
            omega
          have pair := ih ((bs.drop width.val).length) dropLen
            (bs.drop width.val) (idx ++ [u]) _ _ _ _ rfl tail tail2
          exact ⟨pair.1, pair.2⟩
  exact aux bs.length bs idx a b outa outb rfl left right

def UnpackMeaning (input : Slice Std.U8) (count : Std.Usize)
    (initial : alloc.vec.Vec Std.Usize)
    (pair : Answer Unit × alloc.vec.Vec Std.Usize) : Prop :=
  ∃ out : List Std.Usize,
    Unpacked count input.val initial.val pair.1 out ∧ pair.2.val = out

theorem unpackMeaning_unique {input : Slice Std.U8} {count : Std.Usize}
    {initial : alloc.vec.Vec Std.Usize}
    {a b : Answer Unit × alloc.vec.Vec Std.Usize}
    (left : UnpackMeaning input count initial a)
    (right : UnpackMeaning input count initial b) : a = b := by
  obtain ⟨la, ha, va⟩ := left
  obtain ⟨lb, hb, vb⟩ := right
  have pair := unpacked_unique ha hb
  have h1 : a.1 = b.1 := pair.1
  have h2 : a.2 = b.2 := Slice.val_inj (va.trans (pair.2.trans vb.symm))
  exact Prod.ext h1 h2

private theorem split_at_drop (input : Slice Std.U8) (pos : Std.Usize)
    (h : pos.val ≤ input.val.length) :
    ∃ front rest, core.slice.Slice.split_at input pos = Result.ok (front, rest) ∧
      rest.val = input.val.drop pos.val := by
  rw [core.slice.Slice.split_at, ite_eq_left h]
  exact ⟨_, _, rfl, suffix_eq_drop _ _⟩

private theorem unpack_body_done (input : Slice Std.U8) (count : Std.Usize)
    (indices : alloc.vec.Vec Std.Usize) (pos : Std.Usize)
    (h : pos.val = input.val.length) :
    descriptor.schema.files.unpack_loop.body input count indices pos =
      Result.ok (.done (.Ok (), indices)) := by
  have hnot : ¬ pos < Slice.len input := by
    intro hlt
    change pos.val < input.val.length at hlt
    omega
  simp [descriptor.schema.files.unpack_loop.body, hnot]

private theorem unpack_body_varint_error (input : Slice Std.U8) (count : Std.Usize)
    (indices : alloc.vec.Vec Std.Usize) (pos : Std.Usize)
    (hlt : pos.val < input.val.length) (front rest : Slice Std.U8)
    (hsplit : core.slice.Slice.split_at input pos = Result.ok (front, rest))
    (err : wire.Error)
    (word : wire.varint rest = Result.ok (.Err err)) :
    descriptor.schema.files.unpack_loop.body input count indices pos =
      Result.ok (.done (.Err .InvalidImport, indices)) := by
  have hltU : pos < Slice.len input := by
    change pos.val < input.val.length
    exact hlt
  unfold descriptor.schema.files.unpack_loop.body
  simp only [hltU, ite_true, hsplit, bind_ok, word]

private theorem unpack_body_index_error (input : Slice Std.U8) (count : Std.Usize)
    (indices : alloc.vec.Vec Std.Usize) (pos : Std.Usize)
    (hlt : pos.val < input.val.length) (front rest : Slice Std.U8)
    (hsplit : core.slice.Slice.split_at input pos = Result.ok (front, rest))
    (width : Std.Usize) (value : Std.U64)
    (word : wire.varint rest = Result.ok (.Ok (width, value)))
    (err : descriptor.RegistrationError)
    (bad : descriptor.schema.files.index value count = Result.ok (.Err err)) :
    descriptor.schema.files.unpack_loop.body input count indices pos =
      Result.ok (.done (.Err err, indices)) := by
  have hltU : pos < Slice.len input := by
    change pos.val < input.val.length
    exact hlt
  unfold descriptor.schema.files.unpack_loop.body
  simp [hltU, hsplit, bind_ok, word, bad,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, bind_ok]

private theorem unpack_body_step (input : Slice Std.U8) (count : Std.Usize)
    (indices : alloc.vec.Vec Std.Usize) (pos : Std.Usize)
    (hlt : pos.val < input.val.length) (front rest : Slice Std.U8)
    (hsplit : core.slice.Slice.split_at input pos = Result.ok (front, rest))
    (width : Std.Usize) (value : Std.U64) (u : Std.Usize)
    (word : wire.varint rest = Result.ok (.Ok (width, value)))
    (good : descriptor.schema.files.index value count = Result.ok (.Ok u))
    (indices1 : alloc.vec.Vec Std.Usize)
    (push : indices.push u = Result.ok indices1)
    (pos1 : Std.Usize) (add : pos + width = Result.ok pos1) :
    descriptor.schema.files.unpack_loop.body input count indices pos =
      Result.ok (.cont (indices1, pos1)) := by
  have hltU : pos < Slice.len input := by
    change pos.val < input.val.length
    exact hlt
  unfold descriptor.schema.files.unpack_loop.body
  simp only [hltU, ite_true, hsplit, bind_ok, word, good,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  simp [push, add]

set_option maxHeartbeats 4000000 in
private theorem unpack_loop_runs (input : Slice Std.U8) (count : Std.Usize)
    (indices : alloc.vec.Vec Std.Usize) (pos : Std.Usize)
    (hpos : pos.val ≤ input.val.length)
    (hcap : indices.val.length + (input.val.length - pos.val) < UScalarTy.Usize.size)
    (rem : Nat) (hrem : input.val.length - pos.val = rem) :
    ∃ steps answer, steps ≤ rem + 1 ∧
      Runs (fun (st : alloc.vec.Vec Std.Usize × Std.Usize) =>
        descriptor.schema.files.unpack_loop.body input count st.1 st.2)
        (indices, pos) steps (.ok answer) ∧
      ∃ outList, Unpacked count (input.val.drop pos.val) indices.val answer.1 outList ∧
        answer.2.val = outList := by
  induction rem using Nat.strongRecOn generalizing indices pos with
  | ind rem ih =>
    by_cases hlt : pos.val < input.val.length
    · obtain ⟨front, rest, hsplit, hrest⟩ := split_at_drop input pos hpos
      let restSlice : Slice Std.U8 := rest
      obtain ⟨vanswer, veq, vmeaning⟩ := AuthzProof.Varint.total restSlice
      have hrestVal : restSlice.val = input.val.drop pos.val := hrest
      rw [hrestVal] at vmeaning
      have vMeaningInput : AuthzProof.Varint.Meaning (input.val.drop pos.val) vanswer := vmeaning
      cases vanswer with
      | Err err =>
        have hbody := unpack_body_varint_error input count indices pos hlt front rest hsplit err
          (by simpa [restSlice] using veq)
        refine ⟨1, (.Err .InvalidImport, indices), by omega, .done hbody, indices.val,
          .varintError ?nonempty vMeaningInput, rfl⟩
        intro hnil
        have hposlt := hlt
        have hdrop := congrArg List.length hnil
        simp only [List.length_drop, List.length_nil] at hdrop
        omega
      | Ok pair =>
        obtain ⟨width, value⟩ := pair
        have hcons := varint_ok_consumption vMeaningInput
        have hpositive : 0 < width.val := hcons.1
        have hwidthLe : width.val ≤ (input.val.drop pos.val).length := by
          simpa [hrestVal] using hcons.2
        obtain ⟨ianswer, ieq, imeaning⟩ := index_total value count
        cases ianswer with
        | Err err =>
          have herr : err = .InvalidImport := imeaning.2
          have hbody := unpack_body_index_error input count indices pos hlt front rest hsplit
            width value (by simpa [restSlice] using veq) err (by simpa using ieq)
          rw [herr] at hbody
          refine ⟨1, (.Err .InvalidImport, indices), by omega, .done hbody,
            indices.val, .indexError vMeaningInput (by simpa [herr] using imeaning), rfl⟩
        | Ok u =>
          have pushSafe : indices.val.length + 1 < UScalarTy.Usize.size := by
            have hle : width.val ≤ input.val.length - pos.val := by
              rw [List.length_drop] at hwidthLe; exact hwidthLe
            omega
          let indices1 : alloc.vec.Vec Std.Usize :=
            ⟨indices.val ++ [u], by
              rw [List.length_append, List.length_singleton]; exact pushSafe⟩
          have pushEq : indices.push u = Result.ok indices1 :=
            alloc.vec.Vec.push_eq_ok_iff.mpr rfl
          have hwrem : width.val ≤ rem := by
            rw [← hrem]
            simpa [List.length_drop] using hwidthLe
          have posSumRoom : pos.val + width.val < UScalarTy.Usize.size := by
            have hbound := input.bound
            omega
          let pos1 : Std.Usize := ⟨pos.val + width.val, posSumRoom⟩
          have addEq : pos + width = Result.ok pos1 := UScalar.add_of_lt pos width posSumRoom
          have hbody := unpack_body_step input count indices pos hlt front rest hsplit
            width value u (by simpa [restSlice] using veq) (by simpa using ieq)
            indices1 pushEq pos1 addEq
          have hpos1 : pos1.val ≤ input.val.length := by
            dsimp [pos1]
            omega
          have hrem' : input.val.length - pos1.val < rem := by
            dsimp [pos1]; omega
          have hcap' : indices1.val.length + (input.val.length - pos1.val) <
              UScalarTy.Usize.size := by
            change (indices.val ++ [u]).length + (input.val.length - pos1.val) < _
            rw [List.length_append, List.length_singleton]
            dsimp [pos1]
            omega
          obtain ⟨steps, answer, bound, run, outList, rel, outv⟩ :=
            ih _ hrem' indices1 pos1 hpos1 hcap' rfl
          have dropEq : input.val.drop pos1.val = (input.val.drop pos.val).drop width.val := by
            dsimp [pos1]
            rw [List.drop_drop]
          refine ⟨steps + 1, answer, by simp; omega, ?_, outList, ?_, outv⟩
          · apply Runs.cont (x' := (indices1, pos1))
            · exact hbody
            · exact run
          · have tailRel : Unpacked count ((input.val.drop pos.val).drop width.val)
                (indices.val ++ [u]) answer.1 outList := by
              rw [← dropEq]
              exact rel
            rcases answer with ⟨ans, _vec⟩
            cases ans with
            | Ok u0 =>
              cases u0
              exact .stepOk (bs := input.val.drop pos.val) (idx := indices.val)
                (width := width) (value := value) (u := u) (out := outList)
                vMeaningInput imeaning hpositive hwidthLe tailRel
            | Err e =>
              exact .stepErr (bs := input.val.drop pos.val) (idx := indices.val)
                (width := width) (value := value) (u := u) (e := e) (out := outList)
                vMeaningInput imeaning hpositive hwidthLe tailRel
    · have heq : pos.val = input.val.length := by omega
      have hbody := unpack_body_done input count indices pos heq
      have hdrop : input.val.drop pos.val = [] := by
        apply List.drop_eq_nil_of_le
        omega
      refine ⟨1, (.Ok (), indices), by omega, .done hbody, indices.val, ?_, rfl⟩
      rw [hdrop]
      exact .done indices.val

theorem unpack_total (input : Slice Std.U8) (count : Std.Usize)
    (initial : alloc.vec.Vec Std.Usize)
    (cap : initial.val.length + input.val.length < UScalarTy.Usize.size) :
    ∃ pair, descriptor.schema.files.unpack input count initial = Result.ok pair ∧
      UnpackMeaning input count initial pair := by
  have hpos : (⟨0, by decide⟩ : Std.Usize).val ≤ input.val.length := Nat.zero_le _
  have hcap : initial.val.length + (input.val.length - (⟨0, by decide⟩ : Std.Usize).val) <
      UScalarTy.Usize.size := by simpa using cap
  obtain ⟨steps, answer, bound, run, outList, rel, outv⟩ :=
    unpack_loop_runs input count initial ⟨0, by decide⟩ hpos hcap input.val.length rfl
  have hiter : steps ≤ LoopBound.steps (initial, (⟨0, by decide⟩ : Std.Usize)) := by
    change steps ≤ UScalarTy.Usize.size - 0
    have hb := input.bound
    omega
  refine ⟨answer, ?_, outList, by simpa using rel, outv⟩
  unfold descriptor.schema.files.unpack descriptor.schema.files.unpack_loop
  exact run.iterate_eq hiter

theorem unpack_exact (input : Slice Std.U8) (count : Std.Usize)
    (initial : alloc.vec.Vec Std.Usize)
    (cap : initial.val.length + input.val.length < UScalarTy.Usize.size)
    (pair : Answer Unit × alloc.vec.Vec Std.Usize) :
    descriptor.schema.files.unpack input count initial = Result.ok pair ↔
      UnpackMeaning input count initial pair := by
  obtain ⟨actual, eq, spec⟩ := unpack_total input count initial cap
  rw [eq, Result.ok.injEq]
  exact ⟨fun same => same ▸ spec,
    fun other => unpackMeaning_unique spec other⟩

-- ---------------------------------------------------------------------------
-- `import_indices`: scan selected fields in wire order.

def IgnoredField (field : wire.Field) (tag : Std.U32) : Prop :=
  field.number ≠ tag ∨
    ((∀ n : Std.U64, field.value ≠ .Varint n) ∧
     (∀ data : Slice Std.U8, field.value ≠ .Bytes data))

inductive Imported (tag : Std.U32) (count : Std.Usize) :
    List wire.Field → List Std.Usize → Answer (List Std.Usize) → Prop
  | done (idx : List Std.Usize) :
      Imported tag count [] idx (.Ok idx)
  | skip {field : wire.Field} {rest : List wire.Field} {idx : List Std.Usize}
      {result : Answer (List Std.Usize)}
      (ignored : IgnoredField field tag)
      (tail : Imported tag count rest idx result) :
      Imported tag count (field :: rest) idx result
  | varintOk {field : wire.Field} {rest : List wire.Field} {idx : List Std.Usize}
      {result : Answer (List Std.Usize)} {n : Std.U64} {u : Std.Usize}
      (selected : field.number = tag) (value : field.value = .Varint n)
      (good : IndexMeaning n count (.Ok u))
      (tail : Imported tag count rest (idx ++ [u]) result) :
      Imported tag count (field :: rest) idx result
  | varintErr {field : wire.Field} {rest : List wire.Field} {idx : List Std.Usize}
      {n : Std.U64}
      (selected : field.number = tag) (value : field.value = .Varint n)
      (bad : IndexMeaning n count (.Err .InvalidImport)) :
      Imported tag count (field :: rest) idx (.Err .InvalidImport)
  | bytesOk {field : wire.Field} {rest : List wire.Field} {idx : List Std.Usize}
      {result : Answer (List Std.Usize)} {data : Slice Std.U8} {out : List Std.Usize}
      (selected : field.number = tag) (value : field.value = .Bytes data)
      (unpack : Unpacked count data.val idx (.Ok ()) out)
      (tail : Imported tag count rest out result) :
      Imported tag count (field :: rest) idx result
  | bytesErr {field : wire.Field} {rest : List wire.Field} {idx : List Std.Usize}
      {data : Slice Std.U8} {e : descriptor.RegistrationError} {out : List Std.Usize}
      (selected : field.number = tag) (value : field.value = .Bytes data)
      (unpack : Unpacked count data.val idx (.Err e) out) :
      Imported tag count (field :: rest) idx (.Err e)

private theorem ignored_ne_varint {field : wire.Field} {tag : Std.U32}
    (h : IgnoredField field tag) (selected : field.number = tag)
    {n : Std.U64} (value : field.value = .Varint n) : False := by
  rcases h with hne | ⟨hnv, _⟩
  · exact hne selected
  · exact hnv n value

private theorem ignored_ne_bytes {field : wire.Field} {tag : Std.U32}
    (h : IgnoredField field tag) (selected : field.number = tag)
    {data : Slice Std.U8} (value : field.value = .Bytes data) : False := by
  rcases h with hne | ⟨_, hnb⟩
  · exact hne selected
  · exact hnb data value

private theorem varint_ne_bytes {field : wire.Field} {n : Std.U64}
    {data : Slice Std.U8} (hv : field.value = .Varint n)
    (hb : field.value = .Bytes data) : False := by
  rw [hv] at hb
  cases hb

private theorem bytes_injective {field : wire.Field} {d1 d2 : Slice Std.U8}
    (h1 : field.value = .Bytes d1) (h2 : field.value = .Bytes d2) : d1 = d2 := by
  have heq := h1.symm.trans h2
  injection heq

private theorem varint_injective {field : wire.Field} {n1 n2 : Std.U64}
    (h1 : field.value = .Varint n1) (h2 : field.value = .Varint n2) : n1 = n2 := by
  have heq := h1.symm.trans h2
  injection heq

theorem imported_unique {tag : Std.U32} {count : Std.Usize} :
    ∀ (fields : List wire.Field) (idx : List Std.Usize) (a b : Answer (List Std.Usize)),
      Imported tag count fields idx a → Imported tag count fields idx b → a = b := by
  intro fields
  induction fields with
  | nil =>
    intro idx a b left right
    cases left; cases right; rfl
  | cons field rest ih =>
    intro idx a b left right
    cases left with
    | skip ign tail =>
      cases right with
      | skip ign2 tail2 => exact ih idx a b tail tail2
      | varintOk sel val _ _ => exact (ignored_ne_varint ign sel val).elim
      | varintErr sel val _ => exact (ignored_ne_varint ign sel val).elim
      | bytesOk sel val _ _ => exact (ignored_ne_bytes ign sel val).elim
      | bytesErr sel val _ => exact (ignored_ne_bytes ign sel val).elim
    | varintOk sel val good tail =>
      cases right with
      | skip ign _ => exact (ignored_ne_varint ign sel val).elim
      | varintOk sel2 val2 good2 tail2 =>
        have nEq := varint_injective val val2
        subst nEq
        have uEq : _ = _ := core.result.Result.Ok.inj (indexMeaning_unique good good2)
        subst uEq
        exact ih _ a b tail tail2
      | varintErr sel2 val2 bad =>
        have nEq := varint_injective val val2
        subst nEq
        have h := indexMeaning_unique good bad
        cases h
      | bytesOk sel2 val2 _ _ => exact (varint_ne_bytes val val2).elim
      | bytesErr sel2 val2 _ => exact (varint_ne_bytes val val2).elim
    | varintErr sel val bad =>
      cases right with
      | skip ign _ => exact (ignored_ne_varint ign sel val).elim
      | varintOk sel2 val2 good _ =>
        have nEq := varint_injective val val2
        subst nEq
        have h := indexMeaning_unique bad good
        cases h
      | varintErr sel2 val2 bad2 =>
        have nEq := varint_injective val val2
        subst nEq
        rfl
      | bytesOk sel2 val2 _ _ => exact (varint_ne_bytes val val2).elim
      | bytesErr sel2 val2 _ => exact (varint_ne_bytes val val2).elim
    | bytesOk sel val unpack tail =>
      cases right with
      | skip ign _ => exact (ignored_ne_bytes ign sel val).elim
      | varintOk sel2 val2 _ _ => exact (varint_ne_bytes val2 val).elim
      | varintErr sel2 val2 _ => exact (varint_ne_bytes val2 val).elim
      | bytesOk sel2 val2 unpack2 tail2 =>
        have dEq := bytes_injective val val2
        subst dEq
        have pair := unpacked_unique unpack unpack2
        have outEq : _ = _ := pair.2
        subst outEq
        exact ih _ a b tail tail2
      | bytesErr sel2 val2 unpack2 =>
        have dEq := bytes_injective val val2
        subst dEq
        have pair := unpacked_unique unpack unpack2
        cases pair.1
    | bytesErr sel val unpack =>
      cases right with
      | skip ign _ => exact (ignored_ne_bytes ign sel val).elim
      | varintOk sel2 val2 _ _ => exact (varint_ne_bytes val2 val).elim
      | varintErr sel2 val2 _ => exact (varint_ne_bytes val2 val).elim
      | bytesOk sel2 val2 unpack2 _ =>
        have dEq := bytes_injective val val2
        subst dEq
        have pair := unpacked_unique unpack unpack2
        cases pair.1
      | bytesErr sel2 val2 unpack2 =>
        have dEq := bytes_injective val val2
        subst dEq
        have pair := unpacked_unique unpack unpack2
        have eEq : _ = _ := core.result.Result.Err.inj pair.1
        subst eEq
        rfl

theorem unpacked_length_bound {count : Std.Usize} {bs : List Std.U8}
    {idx : List Std.Usize} {a : Answer Unit} {out : List Std.Usize}
    (h : Unpacked count bs idx a out) : out.length ≤ idx.length + bs.length := by
  induction h with
  | done idx => simp
  | varintError => simp
  | indexError => simp
  | stepOk word ok positive fits tail ih =>
    have hlen := ih
    simp only [List.length_append, List.length_singleton, List.length_drop] at hlen ⊢
    omega
  | stepErr word ok positive fits tail ih =>
    have hlen := ih
    simp only [List.length_append, List.length_singleton, List.length_drop] at hlen ⊢
    omega

inductive ImportOutcome (tag : Std.U32) (count : Std.Usize)
    (fields : List wire.Field) (idx : List Std.Usize) :
    Answer (alloc.vec.Vec Std.Usize) → Prop
  | ok {vec : alloc.vec.Vec Std.Usize}
      (h : Imported tag count fields idx (.Ok vec.val)) :
      ImportOutcome tag count fields idx (.Ok vec)
  | err {e : descriptor.RegistrationError}
      (h : Imported tag count fields idx (.Err e)) :
      ImportOutcome tag count fields idx (.Err e)

theorem importOutcome_unique {tag : Std.U32} {count : Std.Usize}
    {fields : List wire.Field} {idx : List Std.Usize}
    {a b : Answer (alloc.vec.Vec Std.Usize)}
    (left : ImportOutcome tag count fields idx a)
    (right : ImportOutcome tag count fields idx b) : a = b := by
  cases left with
  | ok h1 =>
    cases right with
    | ok h2 =>
      have := imported_unique fields idx _ _ h1 h2
      injection this with vEq
      exact congrArg core.result.Result.Ok (Slice.val_inj vEq)
    | err h2 =>
      have := imported_unique fields idx _ _ h1 h2
      cases this
  | err h1 =>
    cases right with
    | ok h2 =>
      have := imported_unique fields idx _ _ h1 h2
      cases this
    | err h2 =>
      exact congrArg core.result.Result.Err (core.result.Result.Err.inj
        (imported_unique fields idx _ _ h1 h2))

private theorem ImportOutcome.wrap_skip {tag : Std.U32} {count : Std.Usize}
    {field : wire.Field} {rest : List wire.Field} {idx : List Std.Usize}
    {answer : Answer (alloc.vec.Vec Std.Usize)}
    (ign : IgnoredField field tag)
    (tail : ImportOutcome tag count rest idx answer) :
    ImportOutcome tag count (field :: rest) idx answer := by
  cases tail with
  | ok h => exact .ok (.skip ign h)
  | err h => exact .err (.skip ign h)

private theorem ImportOutcome.wrap_varint {tag : Std.U32} {count : Std.Usize}
    {field : wire.Field} {rest : List wire.Field} {idx : List Std.Usize}
    {answer : Answer (alloc.vec.Vec Std.Usize)} {n : Std.U64} {u : Std.Usize}
    (sel : field.number = tag) (val : field.value = .Varint n)
    (good : IndexMeaning n count (.Ok u))
    (tail : ImportOutcome tag count rest (idx ++ [u]) answer) :
    ImportOutcome tag count (field :: rest) idx answer := by
  cases tail with
  | ok h => exact .ok (.varintOk sel val good h)
  | err h => exact .err (.varintOk sel val good h)

private theorem ImportOutcome.wrap_bytes {tag : Std.U32} {count : Std.Usize}
    {field : wire.Field} {rest : List wire.Field} {idx : List Std.Usize}
    {answer : Answer (alloc.vec.Vec Std.Usize)} {data : Slice Std.U8} {out : List Std.Usize}
    (sel : field.number = tag) (val : field.value = .Bytes data)
    (unp : Unpacked count data.val idx (.Ok ()) out)
    (tail : ImportOutcome tag count rest out answer) :
    ImportOutcome tag count (field :: rest) idx answer := by
  cases tail with
  | ok h => exact .ok (.bytesOk sel val unp h)
  | err h => exact .err (.bytesOk sel val unp h)

def importWeight : List wire.Field → Nat
  | [] => 0
  | field :: rest =>
      1 + (match field.value with
           | .Bytes data => data.val.length
           | _ => 0) + importWeight rest

private theorem import_body_nil (tag : Std.U32) (count : Std.Usize)
    (indices : alloc.vec.Vec Std.Usize) :
    descriptor.schema.files.import_indices_loop.body tag count ⟨[]⟩ indices =
      Result.ok (.done (.Ok indices)) := by
  simp [descriptor.schema.files.import_indices_loop.body,
    core.slice.iter.IteratorSliceIter.next_nil]

private theorem import_body_skip (tag : Std.U32) (count : Std.Usize)
    (indices : alloc.vec.Vec Std.Usize) (field : wire.Field) (rest : List wire.Field)
    (ign : IgnoredField field tag) :
    descriptor.schema.files.import_indices_loop.body tag count ⟨field :: rest⟩ indices =
      Result.ok (.cont (⟨rest⟩, indices)) := by
  rcases field with ⟨number, value⟩
  unfold descriptor.schema.files.import_indices_loop.body
  simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
  by_cases sel : number = tag
  · subst number
    rcases ign with hne | ⟨hnv, hnb⟩
    · exact (hne rfl).elim
    · cases value with
      | Varint n => exact (hnv n rfl).elim
      | Fixed64 x => simp
      | Bytes data => exact (hnb data rfl).elim
      | Start => simp
      | End => simp
      | Fixed32 x => simp
  · simp [sel]

private theorem import_body_varint_err (tag : Std.U32) (count : Std.Usize)
    (indices : alloc.vec.Vec Std.Usize) (field : wire.Field) (rest : List wire.Field)
    (n : Std.U64) (sel : field.number = tag) (val : field.value = .Varint n)
    (err : descriptor.RegistrationError)
    (bad : descriptor.schema.files.index n count = Result.ok (.Err err)) :
    descriptor.schema.files.import_indices_loop.body tag count ⟨field :: rest⟩ indices =
      Result.ok (.done (.Err err)) := by
  rcases field with ⟨number, value⟩
  dsimp at sel val
  subst number; subst val
  unfold descriptor.schema.files.import_indices_loop.body
  simp [core.slice.iter.IteratorSliceIter.next_cons, bad,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

private theorem import_body_varint_ok (tag : Std.U32) (count : Std.Usize)
    (indices indices1 : alloc.vec.Vec Std.Usize) (field : wire.Field) (rest : List wire.Field)
    (n : Std.U64) (u : Std.Usize) (sel : field.number = tag)
    (val : field.value = .Varint n)
    (good : descriptor.schema.files.index n count = Result.ok (.Ok u))
    (push : indices.push u = Result.ok indices1) :
    descriptor.schema.files.import_indices_loop.body tag count ⟨field :: rest⟩ indices =
      Result.ok (.cont (⟨rest⟩, indices1)) := by
  rcases field with ⟨number, value⟩
  dsimp at sel val
  subst number; subst val
  unfold descriptor.schema.files.import_indices_loop.body
  simp [core.slice.iter.IteratorSliceIter.next_cons, good,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok, push]

private theorem import_body_bytes_ok (tag : Std.U32) (count : Std.Usize)
    (indices indices1 : alloc.vec.Vec Std.Usize) (field : wire.Field) (rest : List wire.Field)
    (data : Slice Std.U8) (sel : field.number = tag) (val : field.value = .Bytes data)
    (unp : descriptor.schema.files.unpack data count indices =
      Result.ok (.Ok (), indices1)) :
    descriptor.schema.files.import_indices_loop.body tag count ⟨field :: rest⟩ indices =
      Result.ok (.cont (⟨rest⟩, indices1)) := by
  rcases field with ⟨number, value⟩
  dsimp at sel val
  subst number; subst val
  unfold descriptor.schema.files.import_indices_loop.body
  simp [core.slice.iter.IteratorSliceIter.next_cons, alloc.vec.Vec.deref, unp,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok]

private theorem import_body_bytes_err (tag : Std.U32) (count : Std.Usize)
    (indices indices1 : alloc.vec.Vec Std.Usize) (field : wire.Field) (rest : List wire.Field)
    (data : Slice Std.U8) (e : descriptor.RegistrationError)
    (sel : field.number = tag) (val : field.value = .Bytes data)
    (unp : descriptor.schema.files.unpack data count indices =
      Result.ok (.Err e, indices1)) :
    descriptor.schema.files.import_indices_loop.body tag count ⟨field :: rest⟩ indices =
      Result.ok (.done (.Err e)) := by
  rcases field with ⟨number, value⟩
  dsimp at sel val
  subst number; subst val
  unfold descriptor.schema.files.import_indices_loop.body
  simp [core.slice.iter.IteratorSliceIter.next_cons, alloc.vec.Vec.deref, unp,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

private theorem ignored_of_value {field : wire.Field} {tag : Std.U32}
    (hnv : ∀ n, field.value ≠ .Varint n) (hnb : ∀ d, field.value ≠ .Bytes d) :
    IgnoredField field tag := Or.inr ⟨hnv, hnb⟩

set_option maxHeartbeats 4000000 in
private theorem import_loop_runs (tag : Std.U32) (count : Std.Usize)
    (fields : List wire.Field) (indices : alloc.vec.Vec Std.Usize)
    (hcap : indices.val.length + importWeight fields < UScalarTy.Usize.size) :
    ∃ steps answer, steps ≤ fields.length + 1 ∧
      Runs (fun (st : core.slice.iter.Iter wire.Field × alloc.vec.Vec Std.Usize) =>
        descriptor.schema.files.import_indices_loop.body tag count st.1 st.2)
        (⟨fields⟩, indices) steps (.ok answer) ∧
      ImportOutcome tag count fields indices.val answer := by
  induction fields generalizing indices with
  | nil =>
    refine ⟨1, .Ok indices, by simp, ?_, .ok (.done indices.val)⟩
    apply Runs.done
    exact import_body_nil tag count indices
  | cons field rest ih =>
    rcases field with ⟨number, value⟩
    by_cases sel : number = tag
    · subst number
      cases value with
      | Varint n =>
        obtain ⟨ianswer, ieq, imeaning⟩ := index_total n count
        cases ianswer with
        | Err err =>
          have herr : err = .InvalidImport := imeaning.2
          have hbody := import_body_varint_err tag count indices ⟨tag, .Varint n⟩ rest n rfl rfl
            err (by simpa [herr] using ieq)
          rw [herr] at hbody
          refine ⟨1, .Err .InvalidImport, by omega, .done hbody,
            .err (.varintErr rfl rfl (by simpa [herr] using imeaning))⟩
        | Ok u =>
          have pushSafe : indices.val.length + 1 < UScalarTy.Usize.size := by
            have hw : importWeight (⟨tag, .Varint n⟩ :: rest) = 1 + importWeight rest := rfl
            rw [hw] at hcap
            omega
          let indices1 : alloc.vec.Vec Std.Usize :=
            ⟨indices.val ++ [u], by
              rw [List.length_append, List.length_singleton]; exact pushSafe⟩
          have pushEq : indices.push u = Result.ok indices1 :=
            alloc.vec.Vec.push_eq_ok_iff.mpr rfl
          have hbody := import_body_varint_ok tag count indices indices1
            ⟨tag, .Varint n⟩ rest n u rfl rfl (by simpa using ieq) pushEq
          have hcapRest : indices1.val.length + importWeight rest < UScalarTy.Usize.size := by
            change (indices.val ++ [u]).length + importWeight rest < _
            rw [List.length_append, List.length_singleton]
            have hw : importWeight (⟨tag, .Varint n⟩ :: rest) = 1 + importWeight rest := rfl
            rw [hw] at hcap
            omega
          obtain ⟨steps, answer, bound, run, outcome⟩ := ih indices1 hcapRest
          refine ⟨steps + 1, answer, by simp; omega, ?_, ?_⟩
          · apply Runs.cont (x' := (⟨rest⟩, indices1))
            · exact hbody
            · exact run
          · exact ImportOutcome.wrap_varint rfl rfl (by simpa using imeaning) outcome
      | Fixed64 x =>
        have ign : IgnoredField ⟨tag, .Fixed64 x⟩ tag :=
          ignored_of_value (fun n h => by cases h) (fun d h => by cases h)
        have hbody := import_body_skip tag count indices ⟨tag, .Fixed64 x⟩ rest ign
        have hcapRest : indices.val.length + importWeight rest < UScalarTy.Usize.size := by
          have hw : importWeight (⟨tag, .Fixed64 x⟩ :: rest) = 1 + importWeight rest := rfl
          rw [hw] at hcap; omega
        obtain ⟨steps, answer, bound, run, outcome⟩ := ih indices hcapRest
        refine ⟨steps + 1, answer, by simp; omega, ?_, ?_⟩
        · apply Runs.cont (x' := (⟨rest⟩, indices))
          · exact hbody
          · exact run
        · exact ImportOutcome.wrap_skip ign outcome
      | Bytes data =>
        have hw : importWeight (⟨tag, .Bytes data⟩ :: rest) =
            1 + data.val.length + importWeight rest := rfl
        have unpackCap : indices.val.length + data.val.length < UScalarTy.Usize.size := by
          rw [hw] at hcap; omega
        obtain ⟨pair, unpEq, unpMean⟩ := unpack_total data count indices unpackCap
        obtain ⟨outList, unpRel, unpVal⟩ := unpMean
        rcases pair with ⟨runit, indices1⟩
        have unpUnfold : descriptor.schema.files.unpack data count indices =
            Result.ok (runit, indices1) := unpEq
        cases runit with
        | Ok u0 =>
          cases u0
          have hbody := import_body_bytes_ok tag count indices indices1
            ⟨tag, .Bytes data⟩ rest data rfl rfl unpUnfold
          have lenBound : indices1.val.length ≤ indices.val.length + data.val.length := by
            rw [unpVal]
            exact unpacked_length_bound unpRel
          have hcapRest : indices1.val.length + importWeight rest < UScalarTy.Usize.size := by
            rw [hw] at hcap; omega
          obtain ⟨steps, answer, bound, run, outcome⟩ := ih indices1 hcapRest
          refine ⟨steps + 1, answer, by simp; omega, ?_, ?_⟩
          · apply Runs.cont (x' := (⟨rest⟩, indices1))
            · exact hbody
            · exact run
          · rw [unpVal] at outcome
            exact ImportOutcome.wrap_bytes rfl rfl unpRel outcome
        | Err e =>
          have hbody := import_body_bytes_err tag count indices indices1
            ⟨tag, .Bytes data⟩ rest data e rfl rfl unpUnfold
          refine ⟨1, .Err e, by omega, .done hbody, ?_⟩
          exact .err (.bytesErr rfl rfl unpRel)
      | Start =>
        have ign : IgnoredField ⟨tag, .Start⟩ tag :=
          ignored_of_value (fun n h => by cases h) (fun d h => by cases h)
        have hbody := import_body_skip tag count indices ⟨tag, .Start⟩ rest ign
        have hw : importWeight (⟨tag, .Start⟩ :: rest) = 1 + importWeight rest := rfl
        have hcapRest : indices.val.length + importWeight rest < UScalarTy.Usize.size := by
          rw [hw] at hcap; omega
        obtain ⟨steps, answer, bound, run, outcome⟩ := ih indices hcapRest
        refine ⟨steps + 1, answer, by simp; omega, ?_, ?_⟩
        · apply Runs.cont (x' := (⟨rest⟩, indices))
          · exact hbody
          · exact run
        · exact ImportOutcome.wrap_skip ign outcome
      | End =>
        have ign : IgnoredField ⟨tag, .End⟩ tag :=
          ignored_of_value (fun n h => by cases h) (fun d h => by cases h)
        have hbody := import_body_skip tag count indices ⟨tag, .End⟩ rest ign
        have hw : importWeight (⟨tag, .End⟩ :: rest) = 1 + importWeight rest := rfl
        have hcapRest : indices.val.length + importWeight rest < UScalarTy.Usize.size := by
          rw [hw] at hcap; omega
        obtain ⟨steps, answer, bound, run, outcome⟩ := ih indices hcapRest
        refine ⟨steps + 1, answer, by simp; omega, ?_, ?_⟩
        · apply Runs.cont (x' := (⟨rest⟩, indices))
          · exact hbody
          · exact run
        · exact ImportOutcome.wrap_skip ign outcome
      | Fixed32 x =>
        have ign : IgnoredField ⟨tag, .Fixed32 x⟩ tag :=
          ignored_of_value (fun n h => by cases h) (fun d h => by cases h)
        have hbody := import_body_skip tag count indices ⟨tag, .Fixed32 x⟩ rest ign
        have hw : importWeight (⟨tag, .Fixed32 x⟩ :: rest) = 1 + importWeight rest := rfl
        have hcapRest : indices.val.length + importWeight rest < UScalarTy.Usize.size := by
          rw [hw] at hcap; omega
        obtain ⟨steps, answer, bound, run, outcome⟩ := ih indices hcapRest
        refine ⟨steps + 1, answer, by simp; omega, ?_, ?_⟩
        · apply Runs.cont (x' := (⟨rest⟩, indices))
          · exact hbody
          · exact run
        · exact ImportOutcome.wrap_skip ign outcome
    · have ign : IgnoredField ⟨number, value⟩ tag := Or.inl sel
      have hbody := import_body_skip tag count indices ⟨number, value⟩ rest ign
      have hcapRest : indices.val.length + importWeight rest < UScalarTy.Usize.size := by
        have hle : importWeight rest ≤ importWeight (⟨number, value⟩ :: rest) := by
          cases value <;> simp [importWeight] <;> omega
        omega
      obtain ⟨steps, answer, bound, run, outcome⟩ := ih indices hcapRest
      refine ⟨steps + 1, answer, by simp; omega, ?_, ?_⟩
      · apply Runs.cont (x' := (⟨rest⟩, indices))
        · exact hbody
        · exact run
      · exact ImportOutcome.wrap_skip ign outcome

def ImportMeaning (r : descriptor.record.Record) (tag : Std.U32) (count : Std.Usize) :
    Rel (alloc.vec.Vec Std.Usize) :=
  ImportOutcome tag count r.fields.val []

theorem importMeaning_unique {r : descriptor.record.Record} {tag : Std.U32}
    {count : Std.Usize} {a b : Answer (alloc.vec.Vec Std.Usize)}
    (left : ImportMeaning r tag count a) (right : ImportMeaning r tag count b) : a = b :=
  importOutcome_unique left right

theorem import_indices_total (r : descriptor.record.Record) (tag : Std.U32)
    (count : Std.Usize)
    (cap : importWeight r.fields.val < UScalarTy.Usize.size) :
    ∃ result, descriptor.schema.files.import_indices r tag count = .ok result ∧
      ImportMeaning r tag count result := by
  obtain ⟨steps, answer, bound, run, outcome⟩ :=
    import_loop_runs tag count r.fields.val (alloc.vec.Vec.new Std.Usize)
      (by simpa using cap)
  have hiter : steps ≤ LoopBound.steps
      ((⟨r.fields.val⟩ : core.slice.iter.Iter wire.Field), alloc.vec.Vec.new Std.Usize) := by
    change steps ≤ r.fields.val.length + 1
    have hsteps := steps
    -- bound is with fields length
    exact bound
  refine ⟨answer, ?_, outcome⟩
  unfold descriptor.schema.files.import_indices descriptor.schema.files.import_indices_loop
  have hslice : core.slice.Slice.iter (alloc.vec.Vec.deref r.fields) =
      Result.ok ⟨r.fields.val⟩ := rfl
  simp only [hslice, bind_ok]
  exact run.iterate_eq hiter

theorem import_indices_exact (r : descriptor.record.Record) (tag : Std.U32)
    (count : Std.Usize)
    (cap : importWeight r.fields.val < UScalarTy.Usize.size)
    (result : Answer (alloc.vec.Vec Std.Usize)) :
    descriptor.schema.files.import_indices r tag count = .ok result ↔
      ImportMeaning r tag count result := by
  obtain ⟨actual, eq, spec⟩ := import_indices_total r tag count cap
  rw [eq, Result.ok.injEq]
  exact ⟨fun same => same ▸ spec,
    fun other => importMeaning_unique spec other⟩

-- ---------------------------------------------------------------------------
-- File.read

theorem recordStringMeaning_unique {r : descriptor.record.Record} {number : Std.U32}
    {a b : Answer name.Text}
    (left : AuthzProof.Record.StringMeaning r number a)
    (right : AuthzProof.Record.StringMeaning r number b) : a = b := by
  have ha := (AuthzProof.Record.string_exact r number a).mpr left
  have hb := (AuthzProof.Record.string_exact r number b).mpr right
  exact Result.ok.inj (ha.symm.trans hb)

theorem recordStringsMeaning_unique {r : descriptor.record.Record} {number : Std.U32}
    {a b : Answer (alloc.vec.Vec _root_.authz.name.Text)}
    (left : AuthzProof.Record.StringsMeaning r number a)
    (right : AuthzProof.Record.StringsMeaning r number b) : a = b := by
  have ha := (AuthzProof.Record.strings_exact r number a).mpr left
  have hb := (AuthzProof.Record.strings_exact r number b).mpr right
  exact Result.ok.inj (ha.symm.trans hb)

inductive FileMeaning (r : descriptor.record.Record) :
    Answer descriptor.schema.File → Prop
  | nameError {e : descriptor.RegistrationError}
      (m1 : AuthzProof.Record.StringMeaning r tag1 (.Err e)) :
      FileMeaning r (.Err e)
  | packageError {name : _root_.authz.name.Text} {e : descriptor.RegistrationError}
      (m1 : AuthzProof.Record.StringMeaning r tag1 (.Ok name))
      (m2 : AuthzProof.Record.StringMeaning r tag2 (.Err e)) :
      FileMeaning r (.Err e)
  | identifierError {name package : _root_.authz.name.Text}
      (m1 : AuthzProof.Record.StringMeaning r tag1 (.Ok name))
      (m2 : AuthzProof.Record.StringMeaning r tag2 (.Ok package))
      (bad : ¬ (name.val ≠ [] ∧ (package.val = [] ∨ AuthzProof.Symbol.Identifier package true))) :
      FileMeaning r (.Err .InvalidIdentifier)
  | dependenciesError {name package : _root_.authz.name.Text} {e : descriptor.RegistrationError}
      (m1 : AuthzProof.Record.StringMeaning r tag1 (.Ok name))
      (m2 : AuthzProof.Record.StringMeaning r tag2 (.Ok package))
      (valid : name.val ≠ [] ∧ (package.val = [] ∨ AuthzProof.Symbol.Identifier package true))
      (m3 : AuthzProof.Record.StringsMeaning r tag3 (.Err e)) :
      FileMeaning r (.Err e)
  | publicError {name package : _root_.authz.name.Text} {deps : alloc.vec.Vec _root_.authz.name.Text}
      {e : descriptor.RegistrationError}
      (m1 : AuthzProof.Record.StringMeaning r tag1 (.Ok name))
      (m2 : AuthzProof.Record.StringMeaning r tag2 (.Ok package))
      (valid : name.val ≠ [] ∧ (package.val = [] ∨ AuthzProof.Symbol.Identifier package true))
      (m3 : AuthzProof.Record.StringsMeaning r tag3 (.Ok deps))
      (m10 : ImportMeaning r tag10 (alloc.vec.Vec.len deps) (.Err e)) :
      FileMeaning r (.Err e)
  | implicitError {name package : _root_.authz.name.Text} {deps : alloc.vec.Vec _root_.authz.name.Text}
      {pub : alloc.vec.Vec Std.Usize} {e : descriptor.RegistrationError}
      (m1 : AuthzProof.Record.StringMeaning r tag1 (.Ok name))
      (m2 : AuthzProof.Record.StringMeaning r tag2 (.Ok package))
      (valid : name.val ≠ [] ∧ (package.val = [] ∨ AuthzProof.Symbol.Identifier package true))
      (m3 : AuthzProof.Record.StringsMeaning r tag3 (.Ok deps))
      (m10 : ImportMeaning r tag10 (alloc.vec.Vec.len deps) (.Ok pub))
      (m11 : ImportMeaning r tag11 (alloc.vec.Vec.len deps) (.Err e)) :
      FileMeaning r (.Err e)
  | optionDependenciesError {name package : _root_.authz.name.Text} {deps : alloc.vec.Vec _root_.authz.name.Text}
      {pub : alloc.vec.Vec Std.Usize} {e : descriptor.RegistrationError}
      (m1 : AuthzProof.Record.StringMeaning r tag1 (.Ok name))
      (m2 : AuthzProof.Record.StringMeaning r tag2 (.Ok package))
      (valid : name.val ≠ [] ∧ (package.val = [] ∨ AuthzProof.Symbol.Identifier package true))
      (m3 : AuthzProof.Record.StringsMeaning r tag3 (.Ok deps))
      (m10 : ImportMeaning r tag10 (alloc.vec.Vec.len deps) (.Ok pub))
      (m11 : ∃ ignored : alloc.vec.Vec Std.Usize,
        ImportMeaning r tag11 (alloc.vec.Vec.len deps) (.Ok ignored))
      (m15 : AuthzProof.Record.StringsMeaning r tag15 (.Err e)) :
      FileMeaning r (.Err e)
  | optionsError {name package : _root_.authz.name.Text} {deps : alloc.vec.Vec _root_.authz.name.Text}
      {pub : alloc.vec.Vec Std.Usize} {optdeps : alloc.vec.Vec _root_.authz.name.Text}
      {e : descriptor.RegistrationError}
      (m1 : AuthzProof.Record.StringMeaning r tag1 (.Ok name))
      (m2 : AuthzProof.Record.StringMeaning r tag2 (.Ok package))
      (valid : name.val ≠ [] ∧ (package.val = [] ∨ AuthzProof.Symbol.Identifier package true))
      (m3 : AuthzProof.Record.StringsMeaning r tag3 (.Ok deps))
      (m10 : ImportMeaning r tag10 (alloc.vec.Vec.len deps) (.Ok pub))
      (m11 : ∃ ignored : alloc.vec.Vec Std.Usize,
        ImportMeaning r tag11 (alloc.vec.Vec.len deps) (.Ok ignored))
      (m15 : AuthzProof.Record.StringsMeaning r tag15 (.Ok optdeps))
      (m8 : AuthzProof.ClientGatewayLaws.RecordMerged.Meaning r tag8 (.Err e)) :
      FileMeaning r (.Err e)
  | success {name package : _root_.authz.name.Text} {deps : alloc.vec.Vec _root_.authz.name.Text}
      {pub : alloc.vec.Vec Std.Usize} {optdeps : alloc.vec.Vec _root_.authz.name.Text}
      {options : descriptor.record.Record}
      (m1 : AuthzProof.Record.StringMeaning r tag1 (.Ok name))
      (m2 : AuthzProof.Record.StringMeaning r tag2 (.Ok package))
      (valid : name.val ≠ [] ∧ (package.val = [] ∨ AuthzProof.Symbol.Identifier package true))
      (m3 : AuthzProof.Record.StringsMeaning r tag3 (.Ok deps))
      (m10 : ImportMeaning r tag10 (alloc.vec.Vec.len deps) (.Ok pub))
      (m11 : ∃ ignored : alloc.vec.Vec Std.Usize,
        ImportMeaning r tag11 (alloc.vec.Vec.len deps) (.Ok ignored))
      (m15 : AuthzProof.Record.StringsMeaning r tag15 (.Ok optdeps))
      (m8 : AuthzProof.ClientGatewayLaws.RecordMerged.Meaning r tag8 (.Ok options)) :
      FileMeaning r (.Ok
        { name := name, package := package, dependencies := deps,
          public_dependencies := pub, option_dependencies := optdeps,
          options := options })

private theorem valid_of_not_bad {name package : _root_.authz.name.Text}
    (bad : ¬ (name.val ≠ [] ∧ (package.val = [] ∨ AuthzProof.Symbol.Identifier package true))) :
    name.val = [] ∨ (name.val ≠ [] ∧ package.val ≠ [] ∧
      ¬ AuthzProof.Symbol.Identifier package true) := by
  by_cases hn : name.val = []
  · exact Or.inl hn
  · right
    refine ⟨hn, ?_, ?_⟩
    · by_cases hp : package.val = []
      · exact (bad ⟨hn, Or.inl hp⟩).elim
      · exact hp
    · intro hid
      exact bad ⟨hn, Or.inr hid⟩

-- Completeness of the File.read semantics: every relation derivation
-- determines the exact generated answer.

theorem fileMeaning_complete (r : descriptor.record.Record)
    (cap : importWeight r.fields.val < UScalarTy.Usize.size)
    (room : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes r.fields.val <
      UScalarTy.Usize.size)
    (result : Answer descriptor.schema.File) (h : FileMeaning r result) :
    descriptor.schema.files.File.read r = .ok result := by
  cases h with
  | nameError m1 =>
    have eq1 : descriptor.record.Record.string r tag1 = Result.ok (.Err _) :=
      (AuthzProof.Record.string_exact r tag1 _).mpr m1
    simp [descriptor.schema.files.File.read, eq1,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame]
  | @packageError name e m1 m2 =>
    have eq1 : descriptor.record.Record.string r tag1 = Result.ok (.Ok name) :=
      (AuthzProof.Record.string_exact r tag1 _).mpr m1
    have eq2 : descriptor.record.Record.string r tag2 = Result.ok (.Err e) :=
      (AuthzProof.Record.string_exact r tag2 _).mpr m2
    simp [descriptor.schema.files.File.read, eq1, eq2, AuthzProof.textIsEmpty,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame]
  | @identifierError name package m1 m2 bad =>
    have eq1 : descriptor.record.Record.string r tag1 = Result.ok (.Ok name) :=
      (AuthzProof.Record.string_exact r tag1 _).mpr m1
    have eq2 : descriptor.record.Record.string r tag2 = Result.ok (.Ok package) :=
      (AuthzProof.Record.string_exact r tag2 _).mpr m2
    rcases valid_of_not_bad bad with hname | ⟨hname, hpkg, hnotid⟩
    · simp [descriptor.schema.files.File.read, eq1, eq2, AuthzProof.textIsEmpty, hname,
        core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    · obtain ⟨ib, eqib, hib⟩ := AuthzProof.Symbol.identifier package true
      have hfalse : ib = false := by
        cases ib with
        | false => rfl
        | true => exact (hnotid (hib.mp rfl)).elim
      simp [descriptor.schema.files.File.read, eq1, eq2, AuthzProof.textIsEmpty,
        hpkg, eqib, hfalse,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok]
  | @dependenciesError name package e m1 m2 valid m3 =>
    have eq1 : descriptor.record.Record.string r tag1 = Result.ok (.Ok name) :=
      (AuthzProof.Record.string_exact r tag1 _).mpr m1
    have eq2 : descriptor.record.Record.string r tag2 = Result.ok (.Ok package) :=
      (AuthzProof.Record.string_exact r tag2 _).mpr m2
    have eq3 : descriptor.record.Record.strings r tag3 = Result.ok (.Err e) :=
      (AuthzProof.Record.strings_exact r tag3 _).mpr m3
    unfold descriptor.schema.files.File.read
    rw [eq1, eq2]
    simp only [AuthzProof.textIsEmpty]
    rcases valid.2 with hp | hid
    · simp [valid.1, hp, eq3, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok]
    · by_cases hp : package.val = []
      · simp [valid.1, hp, eq3, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_ok]
      · obtain ⟨ib, eqib, hib⟩ := AuthzProof.Symbol.identifier package true
        have hibT : ib = true := hib.mpr hid
        simp [valid.1, hp, eqib, hibT, eq3,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_ok]
  | @publicError name package deps e m1 m2 valid m3 m10 =>
    have eq1 : descriptor.record.Record.string r tag1 = Result.ok (.Ok name) :=
      (AuthzProof.Record.string_exact r tag1 _).mpr m1
    have eq2 : descriptor.record.Record.string r tag2 = Result.ok (.Ok package) :=
      (AuthzProof.Record.string_exact r tag2 _).mpr m2
    have eq3 : descriptor.record.Record.strings r tag3 = Result.ok (.Ok deps) :=
      (AuthzProof.Record.strings_exact r tag3 _).mpr m3
    have eq10 : descriptor.schema.files.import_indices r tag10 (alloc.vec.Vec.len deps) =
        Result.ok (.Err e) :=
      (import_indices_exact r tag10 (alloc.vec.Vec.len deps) cap _).mpr m10
    unfold descriptor.schema.files.File.read
    rw [eq1, eq2]
    simp only [AuthzProof.textIsEmpty]
    rcases valid.2 with hp | hid
    · simp [valid.1, hp, eq3, eq10, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok]
    · by_cases hp : package.val = []
      · simp [valid.1, hp, eq3, eq10, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_ok]
      · obtain ⟨ib, eqib, hib⟩ := AuthzProof.Symbol.identifier package true
        have hibT : ib = true := hib.mpr hid
        simp [valid.1, hp, eqib, hibT, eq3, eq10,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_ok]
  | @implicitError name package deps pub e m1 m2 valid m3 m10 m11 =>
    have eq1 : descriptor.record.Record.string r tag1 = Result.ok (.Ok name) :=
      (AuthzProof.Record.string_exact r tag1 _).mpr m1
    have eq2 : descriptor.record.Record.string r tag2 = Result.ok (.Ok package) :=
      (AuthzProof.Record.string_exact r tag2 _).mpr m2
    have eq3 : descriptor.record.Record.strings r tag3 = Result.ok (.Ok deps) :=
      (AuthzProof.Record.strings_exact r tag3 _).mpr m3
    have eq10 : descriptor.schema.files.import_indices r tag10 (alloc.vec.Vec.len deps) =
        Result.ok (.Ok pub) :=
      (import_indices_exact r tag10 (alloc.vec.Vec.len deps) cap _).mpr m10
    have eq11 : descriptor.schema.files.import_indices r tag11 (alloc.vec.Vec.len deps) =
        Result.ok (.Err e) :=
      (import_indices_exact r tag11 (alloc.vec.Vec.len deps) cap _).mpr m11
    unfold descriptor.schema.files.File.read
    rw [eq1, eq2]
    simp only [AuthzProof.textIsEmpty]
    rcases valid.2 with hp | hid
    · simp [valid.1, hp, eq3, eq10, eq11,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok]
    · by_cases hp : package.val = []
      · simp [valid.1, hp, eq3, eq10, eq11,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_ok]
      · obtain ⟨ib, eqib, hib⟩ := AuthzProof.Symbol.identifier package true
        have hibT : ib = true := hib.mpr hid
        simp [valid.1, hp, eqib, hibT, eq3, eq10, eq11,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_ok]
  | @optionDependenciesError name package deps pub e m1 m2 valid m3 m10 m11 m15 =>
    obtain ⟨ignored, m11ok⟩ := m11
    have eq1 : descriptor.record.Record.string r tag1 = Result.ok (.Ok name) :=
      (AuthzProof.Record.string_exact r tag1 _).mpr m1
    have eq2 : descriptor.record.Record.string r tag2 = Result.ok (.Ok package) :=
      (AuthzProof.Record.string_exact r tag2 _).mpr m2
    have eq3 : descriptor.record.Record.strings r tag3 = Result.ok (.Ok deps) :=
      (AuthzProof.Record.strings_exact r tag3 _).mpr m3
    have eq10 : descriptor.schema.files.import_indices r tag10 (alloc.vec.Vec.len deps) =
        Result.ok (.Ok pub) :=
      (import_indices_exact r tag10 (alloc.vec.Vec.len deps) cap _).mpr m10
    have eq11 : descriptor.schema.files.import_indices r tag11 (alloc.vec.Vec.len deps) =
        Result.ok (.Ok ignored) :=
      (import_indices_exact r tag11 (alloc.vec.Vec.len deps) cap _).mpr m11ok
    have eq15 : descriptor.record.Record.strings r tag15 = Result.ok (.Err e) :=
      (AuthzProof.Record.strings_exact r tag15 _).mpr m15
    unfold descriptor.schema.files.File.read
    rw [eq1, eq2]
    simp only [AuthzProof.textIsEmpty]
    rcases valid.2 with hp | hid
    · simp [valid.1, hp, eq3, eq10, eq11, eq15,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok]
    · by_cases hp : package.val = []
      · simp [valid.1, hp, eq3, eq10, eq11, eq15,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_ok]
      · obtain ⟨ib, eqib, hib⟩ := AuthzProof.Symbol.identifier package true
        have hibT : ib = true := hib.mpr hid
        simp [valid.1, hp, eqib, hibT, eq3, eq10, eq11, eq15,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_ok]
  | @optionsError name package deps pub optdeps e m1 m2 valid m3 m10 m11 m15 m8 =>
    obtain ⟨ignored, m11ok⟩ := m11
    have eq1 : descriptor.record.Record.string r tag1 = Result.ok (.Ok name) :=
      (AuthzProof.Record.string_exact r tag1 _).mpr m1
    have eq2 : descriptor.record.Record.string r tag2 = Result.ok (.Ok package) :=
      (AuthzProof.Record.string_exact r tag2 _).mpr m2
    have eq3 : descriptor.record.Record.strings r tag3 = Result.ok (.Ok deps) :=
      (AuthzProof.Record.strings_exact r tag3 _).mpr m3
    have eq10 : descriptor.schema.files.import_indices r tag10 (alloc.vec.Vec.len deps) =
        Result.ok (.Ok pub) :=
      (import_indices_exact r tag10 (alloc.vec.Vec.len deps) cap _).mpr m10
    have eq11 : descriptor.schema.files.import_indices r tag11 (alloc.vec.Vec.len deps) =
        Result.ok (.Ok ignored) :=
      (import_indices_exact r tag11 (alloc.vec.Vec.len deps) cap _).mpr m11ok
    have eq15 : descriptor.record.Record.strings r tag15 = Result.ok (.Ok optdeps) :=
      (AuthzProof.Record.strings_exact r tag15 _).mpr m15
    have eq8 : descriptor.record.Record.merged r tag8 = Result.ok (.Err e) :=
      (AuthzProof.ClientGatewayLaws.RecordMerged.exact r tag8 _ room).mpr m8
    unfold descriptor.schema.files.File.read
    rw [eq1, eq2]
    simp only [AuthzProof.textIsEmpty]
    rcases valid.2 with hp | hid
    · simp [valid.1, hp, eq3, eq10, eq11, eq15, eq8,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok]
    · by_cases hp : package.val = []
      · simp [valid.1, hp, eq3, eq10, eq11, eq15, eq8,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_ok]
      · obtain ⟨ib, eqib, hib⟩ := AuthzProof.Symbol.identifier package true
        have hibT : ib = true := hib.mpr hid
        simp [valid.1, hp, eqib, hibT, eq3, eq10, eq11, eq15, eq8,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_ok]
  | @success name package deps pub optdeps options m1 m2 valid m3 m10 m11 m15 m8 =>
    obtain ⟨ignored, m11ok⟩ := m11
    have eq1 : descriptor.record.Record.string r tag1 = Result.ok (.Ok name) :=
      (AuthzProof.Record.string_exact r tag1 _).mpr m1
    have eq2 : descriptor.record.Record.string r tag2 = Result.ok (.Ok package) :=
      (AuthzProof.Record.string_exact r tag2 _).mpr m2
    have eq3 : descriptor.record.Record.strings r tag3 = Result.ok (.Ok deps) :=
      (AuthzProof.Record.strings_exact r tag3 _).mpr m3
    have eq10 : descriptor.schema.files.import_indices r tag10 (alloc.vec.Vec.len deps) =
        Result.ok (.Ok pub) :=
      (import_indices_exact r tag10 (alloc.vec.Vec.len deps) cap _).mpr m10
    have eq11 : descriptor.schema.files.import_indices r tag11 (alloc.vec.Vec.len deps) =
        Result.ok (.Ok ignored) :=
      (import_indices_exact r tag11 (alloc.vec.Vec.len deps) cap _).mpr m11ok
    have eq15 : descriptor.record.Record.strings r tag15 = Result.ok (.Ok optdeps) :=
      (AuthzProof.Record.strings_exact r tag15 _).mpr m15
    have eq8 : descriptor.record.Record.merged r tag8 = Result.ok (.Ok options) :=
      (AuthzProof.ClientGatewayLaws.RecordMerged.exact r tag8 _ room).mpr m8
    unfold descriptor.schema.files.File.read
    rw [eq1, eq2]
    simp only [AuthzProof.textIsEmpty]
    rcases valid.2 with hp | hid
    · simp [valid.1, hp, eq3, eq10, eq11, eq15, eq8,
        core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    · by_cases hp : package.val = []
      · simp [valid.1, hp, eq3, eq10, eq11, eq15, eq8,
          core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      · obtain ⟨ib, eqib, hib⟩ := AuthzProof.Symbol.identifier package true
        have hibT : ib = true := hib.mpr hid
        simp [valid.1, hp, eqib, hibT, eq3, eq10, eq11, eq15, eq8,
          core.result.Result.Insts.CoreOpsTry.branch, bind_ok]

theorem file_read_total (r : descriptor.record.Record)
    (cap : importWeight r.fields.val < UScalarTy.Usize.size)
    (room : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes r.fields.val <
      UScalarTy.Usize.size) :
    ∃ result, descriptor.schema.files.File.read r = .ok result ∧ FileMeaning r result := by
  obtain ⟨a1, eq1, m1⟩ := AuthzProof.Record.string_total r tag1
  cases a1 with
  | Err e =>
    refine ⟨.Err e, fileMeaning_complete r cap room (.Err e) (.nameError m1), .nameError m1⟩
  | Ok name =>
    obtain ⟨a2, eq2, m2⟩ := AuthzProof.Record.string_total r tag2
    cases a2 with
    | Err e =>
      refine ⟨.Err e, fileMeaning_complete r cap room (.Err e) (.packageError m1 m2),
        .packageError m1 m2⟩
    | Ok package =>
      by_cases valid : name.val ≠ [] ∧
          (package.val = [] ∨ AuthzProof.Symbol.Identifier package true)
      · obtain ⟨a3, eq3, m3⟩ := AuthzProof.Record.strings_total r tag3
        cases a3 with
        | Err e =>
          refine ⟨.Err e, fileMeaning_complete r cap room (.Err e)
            (.dependenciesError m1 m2 valid m3), .dependenciesError m1 m2 valid m3⟩
        | Ok deps =>
          obtain ⟨a10, eq10, m10⟩ :=
            import_indices_total r tag10 (alloc.vec.Vec.len deps) cap
          cases a10 with
          | Err e =>
            refine ⟨.Err e, fileMeaning_complete r cap room (.Err e)
              (.publicError m1 m2 valid m3 m10), .publicError m1 m2 valid m3 m10⟩
          | Ok pub =>
            obtain ⟨a11, eq11, m11⟩ :=
              import_indices_total r tag11 (alloc.vec.Vec.len deps) cap
            cases a11 with
            | Err e =>
              refine ⟨.Err e, fileMeaning_complete r cap room (.Err e)
                (.implicitError m1 m2 valid m3 m10 m11),
                .implicitError m1 m2 valid m3 m10 m11⟩
            | Ok ignored =>
              obtain ⟨a15, eq15, m15⟩ := AuthzProof.Record.strings_total r tag15
              cases a15 with
              | Err e =>
                refine ⟨.Err e, fileMeaning_complete r cap room (.Err e)
                  (.optionDependenciesError m1 m2 valid m3 m10 ⟨ignored, m11⟩ m15),
                  .optionDependenciesError m1 m2 valid m3 m10 ⟨ignored, m11⟩ m15⟩
              | Ok optdeps =>
                obtain ⟨a8, eq8, m8⟩ := AuthzProof.ClientGatewayLaws.RecordMerged.total r tag8 room
                cases a8 with
                | Err e =>
                  refine ⟨.Err e, fileMeaning_complete r cap room (.Err e)
                    (.optionsError m1 m2 valid m3 m10 ⟨ignored, m11⟩ m15 m8),
                    .optionsError m1 m2 valid m3 m10 ⟨ignored, m11⟩ m15 m8⟩
                | Ok options =>
                  let file : descriptor.schema.File :=
                    { name := name, package := package, dependencies := deps,
                      public_dependencies := pub, option_dependencies := optdeps,
                      options := options }
                  refine ⟨.Ok file,
                    fileMeaning_complete r cap room (.Ok file) (.success m1 m2 valid m3 m10
                      ⟨ignored, m11⟩ m15 m8),
                    .success m1 m2 valid m3 m10 ⟨ignored, m11⟩ m15 m8⟩
      · refine ⟨.Err .InvalidIdentifier,
          fileMeaning_complete r cap room (.Err .InvalidIdentifier)
            (.identifierError m1 m2 (fun h => valid h)),
          .identifierError m1 m2 (fun h => valid h)⟩

theorem file_read_exact (r : descriptor.record.Record)
    (cap : importWeight r.fields.val < UScalarTy.Usize.size)
    (room : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes r.fields.val <
      UScalarTy.Usize.size)
    (result : Answer descriptor.schema.File) :
    descriptor.schema.files.File.read r = .ok result ↔ FileMeaning r result := by
  constructor
  · intro h
    obtain ⟨actual, eq, spec⟩ := file_read_total r cap room
    have same : actual = result := Result.ok.inj (eq.symm.trans h)
    subst same
    exact spec
  · intro spec
    exact fileMeaning_complete r cap room result spec

theorem importWeight_eq (fields : List wire.Field) :
    importWeight fields = fields.length +
      AuthzProof.ClientGatewayLaws.RecordMerged.allBytes fields := by
  induction fields with
  | nil => rfl
  | cons field rest ih =>
    cases field with
    | mk number value =>
      cases value <;> simp [importWeight, AuthzProof.ClientGatewayLaws.RecordMerged.allBytes,
        ih] <;> omega

theorem importWeight_le_of_bounded {L : Nat} {r : descriptor.record.Record}
    (hb : AuthzProof.CatalogSize.RecordBounded L r)
    (hall : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes r.fields.val ≤ L) :
    importWeight r.fields.val ≤ 2 * L := by
  rw [importWeight_eq]
  have hlen := hb.1
  omega

-- ---------------------------------------------------------------------------
-- FileDescriptorProto syntax/edition selection.

def proto2Text : name.Text :=
  ⟨[⟨112, by decide⟩, ⟨114, by decide⟩, ⟨111, by decide⟩,
    ⟨116, by decide⟩, ⟨111, by decide⟩, ⟨50, by decide⟩], by decide⟩
def proto3Text : name.Text :=
  ⟨[⟨112, by decide⟩, ⟨114, by decide⟩, ⟨111, by decide⟩,
    ⟨116, by decide⟩, ⟨111, by decide⟩, ⟨51, by decide⟩], by decide⟩
def editionsText : name.Text :=
  ⟨[⟨101, by decide⟩, ⟨100, by decide⟩, ⟨105, by decide⟩, ⟨116, by decide⟩,
    ⟨105, by decide⟩, ⟨111, by decide⟩, ⟨110, by decide⟩, ⟨115, by decide⟩], by decide⟩
def descriptorProtoText : name.Text :=
  ⟨[⟨103, by decide⟩, ⟨111, by decide⟩, ⟨111, by decide⟩, ⟨103, by decide⟩,
    ⟨108, by decide⟩, ⟨101, by decide⟩, ⟨47, by decide⟩, ⟨112, by decide⟩,
    ⟨114, by decide⟩, ⟨111, by decide⟩, ⟨116, by decide⟩, ⟨111, by decide⟩,
    ⟨98, by decide⟩, ⟨117, by decide⟩, ⟨102, by decide⟩, ⟨47, by decide⟩,
    ⟨100, by decide⟩, ⟨101, by decide⟩, ⟨115, by decide⟩, ⟨99, by decide⟩,
    ⟨114, by decide⟩, ⟨105, by decide⟩, ⟨112, by decide⟩, ⟨116, by decide⟩,
    ⟨111, by decide⟩, ⟨114, by decide⟩, ⟨46, by decide⟩, ⟨112, by decide⟩,
    ⟨114, by decide⟩, ⟨111, by decide⟩, ⟨116, by decide⟩, ⟨111, by decide⟩],
    by decide⟩
def googleProtobufText : name.Text :=
  ⟨[⟨103, by decide⟩, ⟨111, by decide⟩, ⟨111, by decide⟩, ⟨103, by decide⟩,
    ⟨108, by decide⟩, ⟨101, by decide⟩, ⟨46, by decide⟩, ⟨112, by decide⟩,
    ⟨114, by decide⟩, ⟨111, by decide⟩, ⟨116, by decide⟩, ⟨111, by decide⟩,
    ⟨98, by decide⟩, ⟨117, by decide⟩, ⟨102, by decide⟩], by decide⟩

def Edition900 (o : Option Std.U64) : Prop :=
  match o with
  | none => False
  | some n => n.val = 900 ∨ n.val = 998

instance (o : Option Std.U64) : Decidable (Edition900 o) := by
  unfold Edition900
  cases o with
  | none => exact isFalse (by simp)
  | some n => exact inferInstance

def EditionRange (o : Option Std.U64) : Prop :=
  match o with
  | none => False
  | some n => 1000 ≤ n.val ∧ n.val ≤ 1002

instance (o : Option Std.U64) : Decidable (EditionRange o) := by
  unfold EditionRange
  cases o with
  | none => exact isFalse (by simp)
  | some n => exact inferInstance

private theorem edition900_eval (o : Option Std.U64) :
    (match o with
      | none => Result.ok false
      | some i => match i with
                  | (UScalar.mk (900) _) => Result.ok true
                  | (UScalar.mk (998) _) => Result.ok true
                  | _ => Result.ok false) =
      Result.ok (decide (Edition900 o)) := by
  cases o with
  | none => rfl
  | some n =>
    obtain ⟨v, hv⟩ := n
    dsimp only
    by_cases h900 : v = 900
    · have hn : (⟨v, hv⟩ : Std.U64) = (⟨900, by decide⟩ : Std.U64) := UScalar.val_inj h900
      rw [hn]
      have hp : Edition900 (some (⟨900, by decide⟩ : Std.U64)) := by
        simp [Edition900]
      rw [decide_eq_true hp]
      rfl
    · by_cases h998 : v = 998
      · have hn : (⟨v, hv⟩ : Std.U64) = (⟨998, by decide⟩ : Std.U64) := UScalar.val_inj h998
        rw [hn]
        have hp : Edition900 (some (⟨998, by decide⟩ : Std.U64)) := by
          simp [Edition900]
        rw [decide_eq_true hp]
        rfl
      · have hne900 : (⟨v, hv⟩ : Std.U64) ≠ (⟨900, by decide⟩ : Std.U64) := by
          intro h; exact h900 (congrArg UScalar.val h)
        have hne998 : (⟨v, hv⟩ : Std.U64) ≠ (⟨998, by decide⟩ : Std.U64) := by
          intro h; exact h998 (congrArg UScalar.val h)
        have hp : ¬ Edition900 (some (⟨v, hv⟩ : Std.U64)) := by
          simp [Edition900, h900, h998]
        rw [decide_eq_false hp]
        split
        · rename_i hpat; exact (hne900 hpat).elim
        · rename_i hpat; exact (hne998 hpat).elim
        · rfl

private theorem editionRange_eval (o : Option Std.U64) :
    (match o with
      | none => Result.ok false
      | some i =>
        if (⟨1000, by decide⟩ : Std.U64) ≤ i
        then if i ≤ (⟨1002, by decide⟩ : Std.U64)
             then Result.ok true
             else Result.ok false
        else Result.ok false) =
      Result.ok (decide (EditionRange o)) := by
  cases o with
  | none => rfl
  | some n =>
    obtain ⟨v, hv⟩ := n
    dsimp only
    by_cases hlo : 1000 ≤ v
    · by_cases hhi : v ≤ 1002
      · have hprop : EditionRange (some (⟨v, hv⟩ : Std.U64)) := ⟨hlo, hhi⟩
        have hle1 : (⟨1000, by decide⟩ : Std.U64) ≤ (⟨v, hv⟩ : Std.U64) := hlo
        have hle2 : (⟨v, hv⟩ : Std.U64) ≤ (⟨1002, by decide⟩ : Std.U64) := hhi
        rw [ite_eq_left hle1, ite_eq_left hle2, decide_eq_true hprop]
      · have hprop : ¬ EditionRange (some (⟨v, hv⟩ : Std.U64)) := by
          simp [EditionRange]; omega
        have hle1 : (⟨1000, by decide⟩ : Std.U64) ≤ (⟨v, hv⟩ : Std.U64) := hlo
        have hle2 : ¬ (⟨v, hv⟩ : Std.U64) ≤ (⟨1002, by decide⟩ : Std.U64) := by
          change ¬ v ≤ 1002; omega
        rw [ite_eq_left hle1, ite_eq_right hle2, decide_eq_false hprop]
    · have hprop : ¬ EditionRange (some (⟨v, hv⟩ : Std.U64)) := by
        simp [EditionRange]; omega
      have hle1 : ¬ (⟨1000, by decide⟩ : Std.U64) ≤ (⟨v, hv⟩ : Std.U64) := by
        change ¬ 1000 ≤ v; exact hlo
      rw [ite_eq_right hle1, decide_eq_false hprop]

inductive RevisionMeaning (r : descriptor.record.Record) : Answer Bool → Prop
  | syntaxError {e : descriptor.RegistrationError}
      (m : AuthzProof.Record.StringMeaning r tag12 (.Err e)) :
      RevisionMeaning r (.Err e)
  | proto2 {syn : name.Text} {o : Option Std.U64}
      (m : AuthzProof.Record.StringMeaning r tag12 (.Ok syn))
      (ev : (AuthzProof.Record.Integers r.fields.val tag14).getLast? = o)
      (cond : syn.val = proto2Text.val ∨
        (syn.val = [] ∧ o = none) ∨ Edition900 o) :
      RevisionMeaning r (.Err .UnsupportedProto2)
  | proto3 {syn : name.Text} {o : Option Std.U64}
      (m : AuthzProof.Record.StringMeaning r tag12 (.Ok syn))
      (ev : (AuthzProof.Record.Integers r.fields.val tag14).getLast? = o)
      (syntaxEq : syn.val = proto3Text.val) (none : o = none) :
      RevisionMeaning r (.Ok true)
  | editions {syn : name.Text} {o : Option Std.U64}
      (m : AuthzProof.Record.StringMeaning r tag12 (.Ok syn))
      (ev : (AuthzProof.Record.Integers r.fields.val tag14).getLast? = o)
      (syntaxEq : syn.val = editionsText.val) (range : EditionRange o) :
      RevisionMeaning r (.Ok false)
  | unsupported {syn : name.Text} {o : Option Std.U64}
      (m : AuthzProof.Record.StringMeaning r tag12 (.Ok syn))
      (ev : (AuthzProof.Record.Integers r.fields.val tag14).getLast? = o)
      (notProto2 : ¬ (syn.val = proto2Text.val ∨
        (syn.val = [] ∧ o = none) ∨ Edition900 o))
      (notProto3 : ¬ (syn.val = proto3Text.val ∧ o = none))
      (notEditions : ¬ (syn.val = editionsText.val ∧ EditionRange o)) :
      RevisionMeaning r (.Err .UnsupportedEdition)

private theorem proto2_slice_val :
    (Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [
      (⟨112, by decide⟩ : Std.U8), (⟨114, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8),
      (⟨116, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨50, by decide⟩ : Std.U8)]
      (by decide))).val = proto2Text.val := rfl

private theorem proto3_slice_val :
    (Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [
      (⟨112, by decide⟩ : Std.U8), (⟨114, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8),
      (⟨116, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨51, by decide⟩ : Std.U8)]
      (by decide))).val = proto3Text.val := rfl

private theorem editions_slice_val :
    (Array.to_slice (Array.make (⟨8, by decide⟩ : Std.Usize) [
      (⟨101, by decide⟩ : Std.U8), (⟨100, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8),
      (⟨116, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8),
      (⟨110, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8)]
      (by decide))).val = editionsText.val := rfl


@[simp] theorem bool_decide_false : decide False = false := rfl
@[simp] theorem bool_decide_true : decide True = true := rfl

private theorem proto2_dec_true {syn : name.Text} (h : syn.val = proto2Text.val) :
    decide (syn.val = (Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [
      (⟨112, by decide⟩ : Std.U8), (⟨114, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8),
      (⟨116, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨50, by decide⟩ : Std.U8)]
      (by decide))).val) = true :=
  decide_eq_true (h.trans proto2_slice_val.symm)

private theorem proto2_dec_false {syn : name.Text} (h : syn.val ≠ proto2Text.val) :
    decide (syn.val = (Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [
      (⟨112, by decide⟩ : Std.U8), (⟨114, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8),
      (⟨116, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨50, by decide⟩ : Std.U8)]
      (by decide))).val) = false :=
  decide_eq_false (fun hEq => h (hEq.trans proto2_slice_val))

private theorem proto3_dec_true {syn : name.Text} (h : syn.val = proto3Text.val) :
    decide (syn.val = (Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [
      (⟨112, by decide⟩ : Std.U8), (⟨114, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8),
      (⟨116, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨51, by decide⟩ : Std.U8)]
      (by decide))).val) = true :=
  decide_eq_true (h.trans proto3_slice_val.symm)

private theorem proto3_dec_false {syn : name.Text} (h : syn.val ≠ proto3Text.val) :
    decide (syn.val = (Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [
      (⟨112, by decide⟩ : Std.U8), (⟨114, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8),
      (⟨116, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨51, by decide⟩ : Std.U8)]
      (by decide))).val) = false :=
  decide_eq_false (fun hEq => h (hEq.trans proto3_slice_val))

private theorem editions_dec_true {syn : name.Text} (h : syn.val = editionsText.val) :
    decide (syn.val = (Array.to_slice (Array.make (⟨8, by decide⟩ : Std.Usize) [
      (⟨101, by decide⟩ : Std.U8), (⟨100, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8),
      (⟨116, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8),
      (⟨110, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8)]
      (by decide))).val) = true :=
  decide_eq_true (h.trans editions_slice_val.symm)

private theorem editions_dec_false {syn : name.Text} (h : syn.val ≠ editionsText.val) :
    decide (syn.val = (Array.to_slice (Array.make (⟨8, by decide⟩ : Std.Usize) [
      (⟨101, by decide⟩ : Std.U8), (⟨100, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8),
      (⟨116, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8),
      (⟨110, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8)]
      (by decide))).val) = false :=
  decide_eq_false (fun hEq => h (hEq.trans editions_slice_val))

theorem revisionMeaning_complete (r : descriptor.record.Record) (result : Answer Bool)
    (h : RevisionMeaning r result) :
    descriptor.schema.files.revision r = .ok result := by
  cases h with
  | @syntaxError e m =>
    have eq12 : descriptor.record.Record.string r tag12 = Result.ok (.Err e) :=
      (AuthzProof.Record.string_exact r tag12 _).mpr m
    unfold descriptor.schema.files.revision
    simp [eq12, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame]
  | @proto2 syn o m ev cond =>
    have eq12 : descriptor.record.Record.string r tag12 = Result.ok (.Ok syn) :=
      (AuthzProof.Record.string_exact r tag12 _).mpr m
    have eq14 : descriptor.record.Record.integer r tag14 = Result.ok o :=
      (AuthzProof.Record.integer_exact r tag14 o).mpr ev
    unfold descriptor.schema.files.revision
    rw [eq12, eq14]
    simp only [bool_decide_false, bool_decide_true, lift, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      AuthzProof.textIs, AuthzProof.textIsEmpty]
    rcases cond with h2 | ⟨hempty, hnone⟩ | h900
    · simp only [bool_decide_false, bool_decide_true, proto2_dec_true h2, ite_true]
    · subst hnone
      have h2 : syn.val ≠ proto2Text.val := by
        rw [hempty]; intro h; cases h
      simp only [bool_decide_false, bool_decide_true, proto2_dec_false h2, Bool.false_eq_true, ite_false,
        hempty, decide_eq_true hempty, ite_true]
      rfl
    · cases o with
      | none => simp [Edition900] at h900
      | some n =>
        have hn : n.val = 900 ∨ n.val = 998 := by simpa [Edition900] using h900
        rcases hn with hv | hv
        · have hnEq : n = (⟨900, by decide⟩ : Std.U64) := UScalar.val_inj hv
          subst hnEq
          by_cases h2 : syn.val = proto2Text.val
          · simp only [bool_decide_false, bool_decide_true, proto2_dec_true h2, ite_true]
          · by_cases he : syn.val = []
            · have h2f := proto2_dec_false h2
              rw [h2f]
              simp only [bool_decide_false, bool_decide_true, Bool.false_eq_true, ite_false,
                he, decide_eq_true he, ite_true,
                core.option.Option.is_none_some]
            · have h2f := proto2_dec_false h2
              rw [h2f]
              simp only [bool_decide_false, bool_decide_true, he, decide_eq_false he,
                Bool.false_eq_true, ite_false, ite_true,
                core.option.Option.is_none_some]
        · have hnEq : n = (⟨998, by decide⟩ : Std.U64) := UScalar.val_inj hv
          subst hnEq
          by_cases h2 : syn.val = proto2Text.val
          · simp only [bool_decide_false, bool_decide_true, proto2_dec_true h2, ite_true]
          · by_cases he : syn.val = []
            · have h2f := proto2_dec_false h2
              rw [h2f]
              simp only [bool_decide_false, bool_decide_true, Bool.false_eq_true, ite_false,
                he, decide_eq_true he, ite_true,
                core.option.Option.is_none_some]
            · have h2f := proto2_dec_false h2
              rw [h2f]
              simp only [bool_decide_false, bool_decide_true, he, decide_eq_false he,
                Bool.false_eq_true, ite_false, ite_true,
                core.option.Option.is_none_some]
  | @proto3 syn o m ev syntaxEq hnone =>
    have eq12 : descriptor.record.Record.string r tag12 = Result.ok (.Ok syn) :=
      (AuthzProof.Record.string_exact r tag12 _).mpr m
    have eq14 : descriptor.record.Record.integer r tag14 = Result.ok o :=
      (AuthzProof.Record.integer_exact r tag14 o).mpr ev
    unfold descriptor.schema.files.revision
    rw [eq12, eq14]
    simp only [bool_decide_false, bool_decide_true, lift, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      AuthzProof.textIs, AuthzProof.textIsEmpty]
    subst hnone
    have hp2 : syn.val ≠ proto2Text.val := by
      rw [syntaxEq]; intro h; cases h
    have he : syn.val ≠ [] := by
      rw [syntaxEq]; intro h; cases h
    simp only [bool_decide_false, bool_decide_true, proto2_dec_false hp2, Bool.false_eq_true, ite_false,
      he, decide_eq_false he, proto3_dec_true syntaxEq, ite_true,
      core.option.Option.is_none_none]
  | @editions syn o m ev syntaxEq range =>
    have eq12 : descriptor.record.Record.string r tag12 = Result.ok (.Ok syn) :=
      (AuthzProof.Record.string_exact r tag12 _).mpr m
    have eq14 : descriptor.record.Record.integer r tag14 = Result.ok o :=
      (AuthzProof.Record.integer_exact r tag14 o).mpr ev
    unfold descriptor.schema.files.revision
    rw [eq12, eq14]
    simp only [bool_decide_false, bool_decide_true, lift, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      AuthzProof.textIs, AuthzProof.textIsEmpty]
    have hp2 : syn.val ≠ proto2Text.val := by
      rw [syntaxEq]; intro h; cases h
    have he : syn.val ≠ [] := by
      rw [syntaxEq]; intro h; cases h
    have hp3 : syn.val ≠ proto3Text.val := by
      rw [syntaxEq]; intro h; cases h
    simp only [bool_decide_false, bool_decide_true, proto2_dec_false hp2, Bool.false_eq_true, ite_false, he, decide_eq_false he,
      proto3_dec_false hp3, editions_dec_true syntaxEq, ite_true]
    rcases o with _ | n
    · simp [EditionRange] at range
    · have hnRange : 1000 ≤ n.val ∧ n.val ≤ 1002 := by
        simpa [EditionRange] using range
      obtain ⟨v, hv⟩ := n
      have hvRange : 1000 ≤ v ∧ v ≤ 1002 := hnRange
      have hp900 : v ≠ 900 := by omega
      have hp998 : v ≠ 998 := by omega
      have hne900 : (⟨v, hv⟩ : Std.U64) ≠ (⟨900, by decide⟩ : Std.U64) := by
        intro h; exact hp900 (congrArg UScalar.val h)
      have hne998 : (⟨v, hv⟩ : Std.U64) ≠ (⟨998, by decide⟩ : Std.U64) := by
        intro h; exact hp998 (congrArg UScalar.val h)
      have hle1 : (⟨1000, by decide⟩ : Std.U64) ≤ (⟨v, hv⟩ : Std.U64) := hvRange.1
      have hle2 : (⟨v, hv⟩ : Std.U64) ≤ (⟨1002, by decide⟩ : Std.U64) := hvRange.2
      simp only [ite_eq_left hle1, ite_eq_left hle2]
      split
      · rename_i hpat; exact (hne900 hpat).elim
      · rename_i hpat; exact (hne998 hpat).elim
      · rfl
  | @unsupported syn o m ev notProto2 notProto3 notEditions =>
    have eq12 : descriptor.record.Record.string r tag12 = Result.ok (.Ok syn) :=
      (AuthzProof.Record.string_exact r tag12 _).mpr m
    have eq14 : descriptor.record.Record.integer r tag14 = Result.ok o :=
      (AuthzProof.Record.integer_exact r tag14 o).mpr ev
    unfold descriptor.schema.files.revision
    rw [eq12, eq14]
    simp only [bool_decide_false, bool_decide_true, lift, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      AuthzProof.textIs, AuthzProof.textIsEmpty]
    have hp2 : syn.val ≠ proto2Text.val := fun h => notProto2 (Or.inl h)
    have hempty : ¬ (syn.val = [] ∧ o = none) := fun h => notProto2 (Or.inr (Or.inl h))
    have h90 : ¬ Edition900 o := fun h => notProto2 (Or.inr (Or.inr h))
    have hp2f := proto2_dec_false hp2
    rcases o with _ | n
    · have he : syn.val ≠ [] := fun h => hempty ⟨h, rfl⟩
      have hp3 : syn.val ≠ proto3Text.val := by
        intro h; apply notProto3; exact ⟨h, rfl⟩
      simp only [bool_decide_false, bool_decide_true, hp2f, Bool.false_eq_true, ite_false, he, decide_eq_false he,
        proto3_dec_false hp3]
      split <;> rfl
    · obtain ⟨v, hv⟩ := n
      have h90n : ¬ Edition900 (some (⟨v, hv⟩ : Std.U64)) := h90
      have hp900 : v ≠ 900 := by
        intro hvEq
        apply h90n
        have hnEq : (⟨v, hv⟩ : Std.U64) = (⟨900, by decide⟩ : Std.U64) := UScalar.val_inj hvEq
        rw [hnEq]; simp [Edition900]
      have hp998 : v ≠ 998 := by
        intro hvEq
        apply h90n
        have hnEq : (⟨v, hv⟩ : Std.U64) = (⟨998, by decide⟩ : Std.U64) := UScalar.val_inj hvEq
        rw [hnEq]; simp [Edition900]
      have hne900 : (⟨v, hv⟩ : Std.U64) ≠ (⟨900, by decide⟩ : Std.U64) := by
        intro h; exact hp900 (congrArg UScalar.val h)
      have hne998 : (⟨v, hv⟩ : Std.U64) ≠ (⟨998, by decide⟩ : Std.U64) := by
        intro h; exact hp998 (congrArg UScalar.val h)
      by_cases he : syn.val = []
      · have hp3ne : syn.val ≠ proto3Text.val := by
          rw [he]; intro h; cases h
        have hedne : syn.val ≠ editionsText.val := by
          rw [he]; intro h; cases h
        have hp3f := proto3_dec_false hp3ne
        have hedF := editions_dec_false hedne
        rw [hp2f, hp3f, hedF]
        simp only [bool_decide_false, bool_decide_true, Bool.false_eq_true, ite_false,
          he, decide_eq_true he, ite_true, core.option.Option.is_none_some]
        split
        · rename_i hpat; exact (hne900 hpat).elim
        · rename_i hpat; exact (hne998 hpat).elim
        · rfl
      · by_cases hp3eq : syn.val = proto3Text.val
        · have hedne : syn.val ≠ editionsText.val := by
            intro h; rw [hp3eq] at h; cases h
          have hp3T := proto3_dec_true hp3eq
          have hedF := editions_dec_false hedne
          simp only [bool_decide_false, bool_decide_true, hp2f, Bool.false_eq_true, ite_false, he, decide_eq_false he, hp3T, ite_true,
            hedF]
          split
          · rename_i hpat; exact (hne900 hpat).elim
          · rename_i hpat; exact (hne998 hpat).elim
          · rfl
        · by_cases hed : syn.val = editionsText.val
          · have hrange : ¬ EditionRange (some (⟨v, hv⟩ : Std.U64)) :=
              fun rng => notEditions ⟨hed, rng⟩
            have hnrange : ¬ (1000 ≤ v ∧ v ≤ 1002) := by
              simpa [EditionRange] using hrange
            simp only [bool_decide_false, bool_decide_true, hp2f, Bool.false_eq_true, ite_false, he, decide_eq_false he,
              editions_dec_true hed, ite_true]
            split
            · rename_i hpat; exact (hne900 hpat).elim
            · rename_i hpat; exact (hne998 hpat).elim
            · by_cases hlo : 1000 ≤ v
              · have hhi : ¬ v ≤ 1002 := by omega
                have hle1 : (⟨1000, by decide⟩ : Std.U64) ≤ (⟨v, hv⟩ : Std.U64) := hlo
                have hle2 : ¬ (⟨v, hv⟩ : Std.U64) ≤ (⟨1002, by decide⟩ : Std.U64) := by
                  change ¬ v ≤ 1002; exact hhi
                rw [ite_eq_left hle1, ite_eq_right hle2]
                simp only [core.option.Option.is_none_some]
                split <;> rfl
              · have hle1 : ¬ (⟨1000, by decide⟩ : Std.U64) ≤ (⟨v, hv⟩ : Std.U64) := by
                  change ¬ 1000 ≤ v; exact hlo
                rw [ite_eq_right hle1]
                split <;> rfl
          · simp only [bool_decide_false, bool_decide_true, hp2f, Bool.false_eq_true, ite_false, he, decide_eq_false he,
              proto3_dec_false hp3eq, editions_dec_false hed]
            split
            · rename_i hpat; exact (hne900 hpat).elim
            · rename_i hpat; exact (hne998 hpat).elim
            · rfl

theorem revision_total (r : descriptor.record.Record) :
    ∃ result, descriptor.schema.files.revision r = .ok result ∧ RevisionMeaning r result := by
  obtain ⟨a12, eq12, m12⟩ := AuthzProof.Record.string_total r tag12
  cases a12 with
  | Err e =>
    refine ⟨.Err e, revisionMeaning_complete r (.Err e) (.syntaxError m12), .syntaxError m12⟩
  | Ok syn =>
    let edition : Option Std.U64 :=
      (AuthzProof.Record.Integers r.fields.val tag14).getLast?
    have ev : (AuthzProof.Record.Integers r.fields.val tag14).getLast? = edition := rfl
    by_cases cond1 : syn.val = proto2Text.val ∨
        (syn.val = [] ∧ edition = none) ∨ Edition900 edition
    · refine ⟨.Err .UnsupportedProto2,
        revisionMeaning_complete r (.Err .UnsupportedProto2)
          (.proto2 m12 ev cond1),
        .proto2 m12 ev cond1⟩
    · by_cases cond2 : syn.val = proto3Text.val ∧ edition = none
      · refine ⟨.Ok true,
          revisionMeaning_complete r (.Ok true)
            (.proto3 m12 ev cond2.1 cond2.2),
          .proto3 m12 ev cond2.1 cond2.2⟩
      · by_cases cond3 : syn.val = editionsText.val ∧ EditionRange edition
        · refine ⟨.Ok false,
            revisionMeaning_complete r (.Ok false)
              (.editions m12 ev cond3.1 cond3.2),
            .editions m12 ev cond3.1 cond3.2⟩
        · refine ⟨.Err .UnsupportedEdition,
            revisionMeaning_complete r (.Err .UnsupportedEdition)
              (.unsupported m12 ev cond1 cond2 cond3),
            .unsupported m12 ev cond1 cond2 cond3⟩

theorem revision_exact (r : descriptor.record.Record) (result : Answer Bool) :
    descriptor.schema.files.revision r = .ok result ↔ RevisionMeaning r result := by
  constructor
  · intro h
    obtain ⟨actual, eq, spec⟩ := revision_total r
    have same : actual = result := Result.ok.inj (eq.symm.trans h)
    subst same
    exact spec
  · intro h
    exact revisionMeaning_complete r result h
