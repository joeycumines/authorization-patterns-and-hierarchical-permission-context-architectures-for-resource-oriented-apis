module
public import AuthzProof.CatalogRegisterMethodsKeys
public import AuthzProof.Authoring
public import AuthzProof.SchemaDecodeFieldsExact
public import AuthzProof.SchemaDecodeFilesImportsExact

/-! # Exact service, method, requirement, key and guard registration laws

Independent relational specifications and exactness proofs for the generated
service-option, method/requirement, key-collection and field-guard phases of
`descriptor::register` and `descriptor::field_guards`.

All laws concern the unedited Rust-derived definitions in `Generated.lean`.
Relations are mathematical specifications; they do not replace the generated
algorithms.  Out-of-scope helper functions (for example the descriptor
annotation/visibility pipeline, shape/standard writer assembly, batch
interpretation and requirement target resolution) enter as explicit helper
hypotheses only where their exact laws are not already available in imported
modules.  Capacity premises are explicit wherever generated arithmetic or
vector growth requires them. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.CatalogRegisterMethodExact

abbrev Answer (α : Type) := core.result.Result α descriptor.RegistrationError

private abbrev zeroU : Std.Usize := ⟨0, by decide⟩
private abbrev oneU : Std.Usize := ⟨1, by decide⟩

-- ---------------------------------------------------------------------------
-- Basic exactness helpers.

private theorem uscalar_ne_iff (a b : Std.Usize) :
    (a != b) = true ↔ a.val ≠ b.val := by
  simp only [bne_iff_ne]
  exact ⟨fun h hv => h (UScalar.val_inj hv), fun h he => h (congrArg UScalar.val he)⟩

private theorem u64_bne_zero_iff (n : Std.U64) :
    (n != (⟨0, by decide⟩ : Std.U64)) = true ↔ n.val ≠ 0 := by
  rw [bne_iff_ne]
  constructor
  · intro h hv; apply h; exact UScalar.val_inj hv
  · intro h he; exact h (congrArg UScalar.val he)

private theorem textEqExact (a b : name.Text) :
    name.Text.Insts.CoreCmpPartialEqText.eq a b = .ok (decide (a = b)) :=
  AuthzProof.textEquality a b

private theorem textNeExact (a b : name.Text) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b =
      .ok (decide (a ≠ b)) := by
  rw [AuthzProof.Primitives.trait_ne_exact]
  simp only [textEqExact]
  by_cases h : a = b <;> simp [h]

private theorem textIsEmptyExact (a : name.Text) :
    name.Text.is_empty a = .ok (decide (a.val = [])) :=
  AuthzProof.textIsEmpty a

private theorem textEq_true_of_eq {a b : name.Text} (h : a = b) :
    name.Text.Insts.CoreCmpPartialEqText.eq a b = .ok true := by
  rw [textEqExact, decide_eq_true h]

private theorem textEq_false_of_ne {a b : name.Text} (h : a ≠ b) :
    name.Text.Insts.CoreCmpPartialEqText.eq a b = .ok false := by
  rw [textEqExact, decide_eq_false h]

private theorem textNe_true_of_ne {a b : name.Text} (h : a ≠ b) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b = .ok true := by
  rw [textNeExact, decide_eq_true h]

private theorem textNe_false_of_eq {a b : name.Text} (h : a = b) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b = .ok false := by
  rw [textNeExact, decide_eq_false (by simp [h])]

private theorem accessClassEq_true_of_eq {a b : descriptor.AccessClass} (h : a = b) :
    descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq a b = .ok true := by
  subst b; cases a <;> rfl

private theorem accessClassEq_false_of_ne {a b : descriptor.AccessClass} (h : a ≠ b) :
    descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq a b = .ok false := by
  cases a <;> cases b <;> first | exact (h rfl).elim | rfl

private theorem accessClassNe_true_of_ne {a b : descriptor.AccessClass} (h : a ≠ b) :
    core.cmp.PartialEq.ne.trait_default
      descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass a b = .ok true := by
  rw [AuthzProof.Primitives.trait_ne_exact]
  simp only [accessClassEq_false_of_ne h]
  rfl

private theorem accessClassNe_false_of_eq {a b : descriptor.AccessClass} (h : a = b) :
    core.cmp.PartialEq.ne.trait_default
      descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass a b = .ok false := by
  rw [AuthzProof.Primitives.trait_ne_exact]
  simp only [accessClassEq_true_of_eq h]
  rfl

private theorem accessClassClone (a : descriptor.AccessClass) :
    descriptor.AccessClass.Insts.CoreCloneClone.clone a = .ok a := by
  cases a <;> rfl

private theorem atomClone (a : domain.Atom) :
    domain.Atom.Insts.CoreCloneClone.clone a = .ok a := by
  cases a with
  | Literal t => simp [domain.Atom.Insts.CoreCloneClone.clone, AuthzProof.textClone]
  | Id t => simp [domain.Atom.Insts.CoreCloneClone.clone, AuthzProof.textClone]

private theorem patternClone (p : domain.Pattern) :
    domain.Pattern.Insts.CoreCloneClone.clone p = .ok p := by
  have h : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone p.atoms = .ok p.atoms :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun a _ => atomClone a)
  simp [domain.Pattern.Insts.CoreCloneClone.clone, h]

private theorem permissionClone (p : descriptor.Permission) :
    descriptor.Permission.Insts.CoreCloneClone.clone p = .ok p := by
  unfold descriptor.Permission.Insts.CoreCloneClone.clone
  simp only [AuthzProof.textClone, accessClassClone, bind_ok]
  rfl

private theorem optionTextClone (value : Option name.Text) :
    core.option.Option.clone name.Text.Insts.CoreCloneClone value = .ok value := by
  cases value with
  | none => rfl
  | some t => simp [core.option.Option.clone, AuthzProof.textClone]

private theorem targetClone (t : descriptor.Target) :
    descriptor.Target.Insts.CoreCloneClone.clone t = .ok t := by
  cases t with
  | Root => rfl
  | Resource p => simp [descriptor.Target.Insts.CoreCloneClone.clone, AuthzProof.textClone]
  | Parent p => simp [descriptor.Target.Insts.CoreCloneClone.clone, AuthzProof.textClone]
  | ParentOf p => simp [descriptor.Target.Insts.CoreCloneClone.clone, AuthzProof.textClone]

private theorem textSliceClone (s : Slice name.Text) :
    alloc.vec.CloneVec.clone name.Text.Insts.CoreCloneClone s = .ok s :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun x _ => AuthzProof.textClone x)

private theorem patternSliceClone (s : Slice domain.Pattern) :
    alloc.vec.CloneVec.clone domain.Pattern.Insts.CoreCloneClone s = .ok s :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun x _ => patternClone x)

private theorem bindingClone (b : descriptor.Binding) :
    descriptor.Binding.Insts.CoreCloneClone.clone b = .ok b := by
  unfold descriptor.Binding.Insts.CoreCloneClone.clone
  simp only [Aeneas.Bounded.lift, core.clone.impls.CloneBool.clone, targetClone,
    patternSliceClone, textSliceClone, bind_ok]

private theorem resourceClone (r : descriptor.Resource) :
    descriptor.Resource.Insts.CoreCloneClone.clone r = .ok r := by
  unfold descriptor.Resource.Insts.CoreCloneClone.clone
  simp only [AuthzProof.textClone, bind_ok]
  have hp : alloc.vec.CloneVec.clone domain.Pattern.Insts.CoreCloneClone r.patterns = .ok r.patterns :=
    patternSliceClone r.patterns
  simp [hp]

-- ---------------------------------------------------------------------------
-- `register.contains` and `register.push_unique_text`.

def PushUniqueRel (out : alloc.vec.Vec name.Text) (value : name.Text)
    (r : Result (Bool × alloc.vec.Vec name.Text)) : Prop :=
  (value ∈ out.val ∧ r = .ok (false, out)) ∨
  (value ∉ out.val ∧ ∃ next, r = .ok (true, next) ∧ next.val = out.val ++ [value]) ∨
  (value ∉ out.val ∧ out.val.length + 1 = UScalarTy.Usize.size ∧
    r = .fail .maximumSizeExceeded)

def FieldPushUniqueRel (out : alloc.vec.Vec name.Text) (value : name.Text)
    (r : Result (alloc.vec.Vec name.Text)) : Prop :=
  (value ∈ out.val ∧ r = .ok out) ∨
  (value ∉ out.val ∧ ∃ next, r = .ok next ∧ next.val = out.val ++ [value]) ∨
  (value ∉ out.val ∧ out.val.length + 1 = UScalarTy.Usize.size ∧
    r = .fail .maximumSizeExceeded)

theorem push_unique_text_exact (out : alloc.vec.Vec name.Text) (value : name.Text) :
    PushUniqueRel out value (descriptor.register.push_unique_text out value) := by
  obtain ⟨found, hfound, hfoundSpec⟩ := AuthzProof.CatalogInterpret.contains_exact out value
  unfold descriptor.register.push_unique_text
  simp only [alloc.vec.Vec.deref_eq, hfound, bind_ok]
  cases found with
  | true =>
    have hmem : value ∈ out.val := hfoundSpec.mp rfl
    exact Or.inl ⟨hmem, rfl⟩
  | false =>
    have hnot : value ∉ out.val := fun hm => by
      have h : false = true := hfoundSpec.mpr hm
      cases h
    have hclone := AuthzProof.textClone value
    simp only [hclone, bind_ok]
    by_cases fit : out.val.length + 1 < UScalarTy.Usize.size
    · let next : alloc.vec.Vec name.Text := ⟨out.val ++ [value], by simpa using fit⟩
      have hpush : alloc.vec.Vec.push out value = .ok next :=
        alloc.vec.Vec.push_of_lt out value fit
      simp only [hpush]
      exact Or.inr (Or.inl ⟨hnot, next, rfl, rfl⟩)
    · have hfull : out.val.length + 1 = UScalarTy.Usize.size := by
        have hb : out.val.length < UScalarTy.Usize.size := out.bound
        omega
      have hpush : alloc.vec.Vec.push out value = .fail .maximumSizeExceeded :=
        (alloc.vec.Vec.push_eq_fail_iff).mpr ⟨by omega, rfl⟩
      simp only [hpush]
      exact Or.inr (Or.inr ⟨hnot, hfull, rfl⟩)

theorem push_unique_text_success_of_room (out : alloc.vec.Vec name.Text) (value : name.Text)
    (room : out.val.length + 1 < UScalarTy.Usize.size) :
    ∃ b next, descriptor.register.push_unique_text out value = .ok (b, next) ∧
      ((value ∈ out.val ∧ b = false ∧ next = out) ∨
       (value ∉ out.val ∧ b = true ∧ next.val = out.val ++ [value])) := by
  obtain ⟨found, hfound, hfoundSpec⟩ := AuthzProof.CatalogInterpret.contains_exact out value
  cases found with
  | true =>
    have hmem : value ∈ out.val := hfoundSpec.mp rfl
    refine ⟨false, out, ?_, Or.inl ⟨hmem, rfl, rfl⟩⟩
    unfold descriptor.register.push_unique_text
    simp only [alloc.vec.Vec.deref_eq, hfound, bind_ok]
    rfl
  | false =>
    have hnot : value ∉ out.val := fun hm => by
      have h : false = true := hfoundSpec.mpr hm
      cases h
    have hclone := AuthzProof.textClone value
    let next : alloc.vec.Vec name.Text := ⟨out.val ++ [value], by simpa using room⟩
    have hpush : alloc.vec.Vec.push out value = .ok next :=
      alloc.vec.Vec.push_of_lt out value room
    refine ⟨true, next, ?_, Or.inr ⟨hnot, rfl, rfl⟩⟩
    unfold descriptor.register.push_unique_text
    simp only [alloc.vec.Vec.deref_eq, hfound, bind_ok, Bool.false_eq_true, ite_false,
      hclone, hpush]

theorem field_text_contains_exact (values : Slice name.Text) (item : name.Text) :
    ∃ b, descriptor.field_guards.text_contains values item = .ok b ∧
      (b = true ↔ item ∈ values.val) := by
  have loop : ∀ (n : Nat) (i : Std.Usize), values.val.length - i.val = n →
      i.val ≤ values.val.length →
      ∃ steps b, steps ≤ values.val.length - i.val + 1 ∧
        Runs (fun j => descriptor.field_guards.text_contains_loop.body values item j) i steps
          (.ok b) ∧
        (b = true ↔ ∃ j, i.val ≤ j ∧ j < values.val.length ∧
          ∃ (hj : j < values.val.length), values.val[j]'hj = item) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i hrem hi
      by_cases hlt : i.val < values.val.length
      · have hltU : i < Slice.len values := by change i.val < values.val.length; exact hlt
        have hidx : Slice.index_usize values i = .ok (values.val[i.val]'hlt) :=
          Slice.index_usize_of_lt values i hlt
        have hnextBound : i.val + 1 < UScalarTy.Usize.size := by
          have := values.bound; omega
        let next : Std.Usize := ⟨i.val + 1, hnextBound⟩
        have hinc : i + oneU = Result.ok next := by
          simpa [next, oneU] using UScalar.add_of_lt i oneU hnextBound
        have hnextLe : next.val ≤ values.val.length := by change i.val + 1 ≤ _; omega
        have hremNext : values.val.length - next.val = n - 1 := by change values.val.length - (i.val + 1) = n - 1; omega
        by_cases heq : values.val[i.val]'hlt = item
        · have hbody : descriptor.field_guards.text_contains_loop.body values item i =
              .ok (.done true) := by
            unfold descriptor.field_guards.text_contains_loop.body
            simp only [hltU, ite_true, hidx, bind_ok, textEq_true_of_eq heq]
          refine ⟨1, true, by omega, Runs.done hbody, ?_⟩
          constructor
          · intro _; exact ⟨i.val, Nat.le_refl _, hlt, hlt, heq⟩
          · intro _; rfl
        · have hbody : descriptor.field_guards.text_contains_loop.body values item i =
              .ok (.cont next) := by
            unfold descriptor.field_guards.text_contains_loop.body
            simp only [hltU, ite_true, hidx, bind_ok, textEq_false_of_ne heq, Bool.false_eq_true,
              ite_false, hinc]
          obtain ⟨steps, b, bound, run, spec⟩ := ih (n - 1) (by omega) next hremNext hnextLe
          refine ⟨steps + 1, b, by omega, Runs.cont hbody run, ?_⟩
          rw [spec]
          constructor
          · rintro ⟨j, hle, hjl, hj, hjeq⟩
            exact ⟨j, by omega, hjl, hj, hjeq⟩
          · rintro ⟨j, hle, hjl, hj, hjeq⟩
            have hne : j ≠ i.val := by
              intro hji; subst hji; exact heq hjeq
            exact ⟨j, by omega, hjl, hj, hjeq⟩
      · have hbody : descriptor.field_guards.text_contains_loop.body values item i =
            .ok (.done false) := by
          unfold descriptor.field_guards.text_contains_loop.body
          have hnot : ¬ i < Slice.len values := by change ¬ i.val < values.val.length; omega
          simp [hnot]
        refine ⟨1, false, by omega, Runs.done hbody, ?_⟩
        constructor
        · intro h; cases h
        · rintro ⟨j, hle, hjl, _⟩; omega
  obtain ⟨steps, b, bound, run, spec⟩ :=
    loop values.val.length zeroU (by simp) (Nat.zero_le _)
  refine ⟨b, ?_, ?_⟩
  · unfold descriptor.field_guards.text_contains
    unfold descriptor.field_guards.text_contains_loop
    have hb : steps ≤ LoopBound.steps zeroU := by
      change steps ≤ UScalarTy.Usize.size - 0
      have := values.bound
      omega
    exact run.iterate_eq hb
  · rw [spec]
    constructor
    · rintro ⟨j, _, hjl, hj, hjeq⟩
      exact List.mem_iff_getElem.mpr ⟨j, hj, hjeq⟩
    · intro hmem
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨j, Nat.zero_le _, hj, hj, rfl⟩

theorem field_push_unique_text_exact (out : alloc.vec.Vec name.Text) (value : name.Text) :
    FieldPushUniqueRel out value (descriptor.field_guards.push_unique_text out value) := by
  obtain ⟨found, hfound, hfoundSpec⟩ := field_text_contains_exact out value
  unfold descriptor.field_guards.push_unique_text
  simp only [alloc.vec.Vec.deref_eq, hfound, bind_ok]
  cases found with
  | true =>
    have hmem : value ∈ out.val := hfoundSpec.mp rfl
    exact Or.inl ⟨hmem, rfl⟩
  | false =>
    have hnot : value ∉ out.val := fun hm => by
      have h : false = true := hfoundSpec.mpr hm
      cases h
    have hclone := AuthzProof.textClone value
    simp only [hclone, bind_ok]
    by_cases fit : out.val.length + 1 < UScalarTy.Usize.size
    · let next : alloc.vec.Vec name.Text := ⟨out.val ++ [value], by simpa using fit⟩
      have hpush : alloc.vec.Vec.push out value = .ok next :=
        alloc.vec.Vec.push_of_lt out value fit
      simp only [hpush]
      exact Or.inr (Or.inl ⟨hnot, next, rfl, rfl⟩)
    · have hfull : out.val.length + 1 = UScalarTy.Usize.size := by
        have hb : out.val.length < UScalarTy.Usize.size := out.bound
        omega
      have hpush : alloc.vec.Vec.push out value = .fail .maximumSizeExceeded :=
        (alloc.vec.Vec.push_eq_fail_iff).mpr ⟨by omega, rfl⟩
      simp only [hpush]
      exact Or.inr (Or.inr ⟨hnot, hfull, rfl⟩)


-- ---------------------------------------------------------------------------
-- Generic iterator-loop equations for two-component loop states.

private theorem iterSnd_loop_nil_done {α β σ : Type}
    (body : Iter α × σ → Result (ControlFlow (Iter α × σ) β))
    (state : σ) (y : β)
    (h : body (⟨[]⟩, state) = .ok (.done y)) :
    loop body (⟨[]⟩, state) = .ok y := by
  unfold loop
  change iterate body (([] : List α).length + 1) (⟨[]⟩, state) = .ok y
  simp [iterate, h]

private theorem iterSnd_loop_nil_fail {α β σ : Type}
    (body : Iter α × σ → Result (ControlFlow (Iter α × σ) β))
    (state : σ) (e : Error)
    (h : body (⟨[]⟩, state) = .fail e) :
    loop body (⟨[]⟩, state) = .fail e := by
  unfold loop
  change iterate body (([] : List α).length + 1) (⟨[]⟩, state) = .fail e
  simp [iterate, h]

private theorem iterSnd_loop_cons_done {α β σ : Type}
    (body : Iter α × σ → Result (ControlFlow (Iter α × σ) β))
    (x : α) (xs : List α) (state : σ) (y : β)
    (h : body (⟨x :: xs⟩, state) = .ok (.done y)) :
    loop body (⟨x :: xs⟩, state) = .ok y := by
  unfold loop
  change iterate body ((x :: xs).length + 1) (⟨x :: xs⟩, state) = .ok y
  simp [iterate, h]

private theorem iterSnd_loop_cons_fail {α β σ : Type}
    (body : Iter α × σ → Result (ControlFlow (Iter α × σ) β))
    (x : α) (xs : List α) (state : σ) (e : Error)
    (h : body (⟨x :: xs⟩, state) = .fail e) :
    loop body (⟨x :: xs⟩, state) = .fail e := by
  unfold loop
  change iterate body ((x :: xs).length + 1) (⟨x :: xs⟩, state) = .fail e
  simp [iterate, h]

private theorem iterSnd_loop_cons_cont {α β σ : Type}
    (body : Iter α × σ → Result (ControlFlow (Iter α × σ) β))
    (x : α) (xs : List α) (state state' : σ)
    (h : body (⟨x :: xs⟩, state) = .ok (.cont (⟨xs⟩, state'))) :
    loop body (⟨x :: xs⟩, state) = loop body (⟨xs⟩, state') := by
  unfold loop
  change iterate body ((x :: xs).length + 1) (⟨x :: xs⟩, state) =
    iterate body (xs.length + 1) (⟨xs⟩, state')
  simp [iterate, h]

-- ---------------------------------------------------------------------------
-- `Schema.service_options`

abbrev emptyText : name.Text :=
  (Str.ofBytes []).bytes

def RawEntry (entry : descriptor.record.Record)
    (e : descriptor.register.ImportedEntry) : Prop :=
  AuthzProof.Record.StringMeaning entry (⟨1, by decide⟩ : Std.U32) (.Ok e.method) ∧
  AuthzProof.ClientGatewayLaws.RecordOption.Meaning entry (⟨2, by decide⟩ : Std.U32) (.Ok e.authz) ∧
  e.no_side_effects =
    (SchemaDecodeFieldsExact.numberVal entry (⟨3, by decide⟩ : Std.U32) != (⟨0, by decide⟩ : Std.U64)) ∧
  e.unimplemented =
    (SchemaDecodeFieldsExact.numberVal entry (⟨4, by decide⟩ : Std.U32) != (⟨0, by decide⟩ : Std.U64))

def EntryInvalidReference (e : descriptor.register.ImportedEntry) : Prop :=
  e.method.val = [] ∨
    (e.unimplemented = true ∧ (e.authz ≠ none ∨ e.no_side_effects = true))

def EntryAmbiguous (e : descriptor.register.ImportedEntry) : Prop :=
  e.method.val ≠ [] ∧ e.unimplemented = false ∧ e.authz = none

def EntryValid (e : descriptor.register.ImportedEntry) : Prop :=
  e.method.val ≠ [] ∧
    ((e.unimplemented = true ∧ e.authz = none ∧ e.no_side_effects = false) ∨
     (e.unimplemented = false ∧ e.authz ≠ none))

def SplitOk (method : name.Text) : Prop :=
  ∃ service rpc, AuthzProof.CatalogInterpret.SplitMeaning method (.Ok (service, rpc))

def SplitErr (method : name.Text) : Prop :=
  AuthzProof.CatalogInterpret.SplitMeaning method (.Err .InvalidReference)

/-- Independent semantics of the imported-entry loop of `service_options`. -/
inductive ImportedLoopRel (value : descriptor.record.Record) :
    List descriptor.record.Record → alloc.vec.Vec descriptor.register.ImportedEntry →
      Result (Answer descriptor.register.ServiceOptions) → Prop
  | finish (imported : alloc.vec.Vec descriptor.register.ImportedEntry)
      (api : name.Text)
      (hs : AuthzProof.Record.StringMeaning value (⟨1, by decide⟩ : Std.U32) (.Ok api)) :
      ImportedLoopRel value [] imported
        (.ok (.Ok { api := api,
                    required :=
                      (SchemaDecodeFieldsExact.numberVal value (⟨2, by decide⟩ : Std.U32) !=
                        (⟨0, by decide⟩ : Std.U64)),
                    imported := imported }))
  | finishErr (imported : alloc.vec.Vec descriptor.register.ImportedEntry)
      (error : descriptor.RegistrationError)
      (hs : AuthzProof.Record.StringMeaning value (⟨1, by decide⟩ : Std.U32) (.Err error)) :
      ImportedLoopRel value [] imported (.ok (.Err error))
  | stringErr (entry : descriptor.record.Record)
      (rest : List descriptor.record.Record)
      (imported : alloc.vec.Vec descriptor.register.ImportedEntry)
      (error : descriptor.RegistrationError)
      (hs : AuthzProof.Record.StringMeaning entry (⟨1, by decide⟩ : Std.U32) (.Err error)) :
      ImportedLoopRel value (entry :: rest) imported (.ok (.Err error))
  | optionErr (entry : descriptor.record.Record)
      (rest : List descriptor.record.Record)
      (imported : alloc.vec.Vec descriptor.register.ImportedEntry)
      (method : name.Text) (error : descriptor.RegistrationError)
      (hs : AuthzProof.Record.StringMeaning entry (⟨1, by decide⟩ : Std.U32) (.Ok method))
      (ho : AuthzProof.ClientGatewayLaws.RecordOption.Meaning entry (⟨2, by decide⟩ : Std.U32) (.Err error)) :
      ImportedLoopRel value (entry :: rest) imported (.ok (.Err error))
  | invalidRef (entry : descriptor.record.Record)
      (rest : List descriptor.record.Record)
      (imported : alloc.vec.Vec descriptor.register.ImportedEntry)
      (e : descriptor.register.ImportedEntry)
      (hraw : RawEntry entry e) (hbad : EntryInvalidReference e) :
      ImportedLoopRel value (entry :: rest) imported
        (.ok (.Err .InvalidReference))
  | ambiguous (entry : descriptor.record.Record)
      (rest : List descriptor.record.Record)
      (imported : alloc.vec.Vec descriptor.register.ImportedEntry)
      (e : descriptor.register.ImportedEntry)
      (hraw : RawEntry entry e) (hamb : EntryAmbiguous e) :
      ImportedLoopRel value (entry :: rest) imported
        (.ok (.Err .AmbiguousDeclaration))
  | splitRef (entry : descriptor.record.Record)
      (rest : List descriptor.record.Record)
      (imported : alloc.vec.Vec descriptor.register.ImportedEntry)
      (e : descriptor.register.ImportedEntry)
      (hraw : RawEntry entry e) (hvalid : EntryValid e)
      (hs : SplitErr e.method) :
      ImportedLoopRel value (entry :: rest) imported
        (.ok (.Err .InvalidReference))
  | duplicate (entry : descriptor.record.Record)
      (rest : List descriptor.record.Record)
      (imported : alloc.vec.Vec descriptor.register.ImportedEntry)
      (e : descriptor.register.ImportedEntry)
      (hraw : RawEntry entry e) (hvalid : EntryValid e)
      (hs : SplitOk e.method)
      (hdup : ∃ prior ∈ imported.val, prior.method = e.method) :
      ImportedLoopRel value (entry :: rest) imported
        (.ok (.Err .DuplicateOption))
  | pushed (entry : descriptor.record.Record)
      (rest : List descriptor.record.Record)
      (imported : alloc.vec.Vec descriptor.register.ImportedEntry)
      (e : descriptor.register.ImportedEntry)
      (next : alloc.vec.Vec descriptor.register.ImportedEntry)
      (r : Result (Answer descriptor.register.ServiceOptions))
      (hraw : RawEntry entry e) (hvalid : EntryValid e)
      (hs : SplitOk e.method)
      (hnotdup : ¬ ∃ prior ∈ imported.val, prior.method = e.method)
      (hnext : next.val = imported.val ++ [e])
      (hrest : ImportedLoopRel value rest next r) :
      ImportedLoopRel value (entry :: rest) imported r
  | full (entry : descriptor.record.Record)
      (rest : List descriptor.record.Record)
      (imported : alloc.vec.Vec descriptor.register.ImportedEntry)
      (e : descriptor.register.ImportedEntry)
      (hraw : RawEntry entry e) (hvalid : EntryValid e)
      (hs : SplitOk e.method)
      (hnotdup : ¬ ∃ prior ∈ imported.val, prior.method = e.method)
      (hfull : imported.val.length + 1 = UScalarTy.Usize.size) :
      ImportedLoopRel value (entry :: rest) imported
        (.fail .maximumSizeExceeded)

def ServiceOptionsMeaning (_schema : descriptor.schema.Schema)
    (_service : descriptor.schema.Service)
    (ann : Result (Answer (Option descriptor.record.Record)))
    (result : Result (Answer descriptor.register.ServiceOptions)) : Prop :=
  match ann with
  | .fail e => result = .fail e
  | .exhausted => result = .exhausted
  | .ok (.Err e) => result = .ok (.Err e)
  | .ok (.Ok none) =>
      result = .ok (.Ok {
        api := emptyText, required := false,
        imported := alloc.vec.Vec.new descriptor.register.ImportedEntry })
  | .ok (.Ok (some value)) =>
      ∃ msgAnswer : Answer (alloc.vec.Vec descriptor.record.Record),
        AuthzProof.ClientGatewayLaws.RecordMessages.Meaning value (⟨3, by decide⟩ : Std.U32) msgAnswer ∧
          match msgAnswer with
          | .Err e => result = .ok (.Err e)
          | .Ok entries =>
              ImportedLoopRel value entries.val
                (alloc.vec.Vec.new descriptor.register.ImportedEntry) result

end AuthzProof.CatalogRegisterMethodExact
