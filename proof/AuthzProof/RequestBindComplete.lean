module
public import AuthzProof.PlanShapeLaws
public import AuthzProof.Guards
public import AuthzProof.NameBytes
public import AuthzProof.DescriptorHelpers

/-! Completeness of non-decoder request-binding helper totality and composition
    of unconditional request binding under explicit message invariants. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.RequestBindComplete

open AuthzProof.RequestTotalLaws
open AuthzProof.RequestInnerLaws

theorem total_of_eq_ok' {α : Type} {r : Result α} {a : α} (h : r = .ok a) : Total r :=
  ⟨a, h⟩

@[simp] theorem usize_size' : UScalarTy.Usize.size = 18446744073709551616 := rfl

theorem usize_add_one_ok (i : Std.Usize) (h : i.val + 1 < UScalarTy.Usize.size) :
    ∃ j : Std.Usize, i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j ∧ j.val = i.val + 1 := by
  refine ⟨⟨i.val + 1, h⟩, ?_, rfl⟩
  exact UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) h

theorem usize_add_ok (a b : Std.Usize) (h : a.val + b.val < UScalarTy.Usize.size) :
    ∃ c : Std.Usize, a + b = Result.ok c ∧ c.val = a.val + b.val := by
  refine ⟨⟨a.val + b.val, h⟩, ?_, rfl⟩
  exact UScalar.add_of_lt a b h

theorem usize_sub_ok (a b : Std.Usize) (h : b.val ≤ a.val) :
    ∃ c : Std.Usize, a - b = Result.ok c ∧ c.val = a.val - b.val := by
  refine ⟨⟨a.val - b.val, ?_⟩, ?_, rfl⟩
  · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.bound
  · exact UScalar.sub_of_le a b h

private theorem atom_clone_eq (a : domain.Atom) :
    domain.Atom.Insts.CoreCloneClone.clone a = .ok a := by
  cases a with
  | Literal text =>
    simp [domain.Atom.Insts.CoreCloneClone.clone, AuthzProof.textClone, bind_ok]
  | Id label =>
    simp [domain.Atom.Insts.CoreCloneClone.clone, AuthzProof.textClone, bind_ok]

private theorem pattern_clone_eq (p : domain.Pattern) :
    domain.Pattern.Insts.CoreCloneClone.clone p = .ok p := by
  have hc : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone p.atoms =
      .ok p.atoms :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun a _ => atom_clone_eq a)
  simp [domain.Pattern.Insts.CoreCloneClone.clone, hc]

theorem geometry_pattern_parent_total (p : domain.Pattern) :
    Total (descriptor.geometry.Pattern.parent p) := by
  unfold descriptor.geometry.Pattern.parent
  have hc : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone p.atoms =
      .ok p.atoms :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun a _ => atom_clone_eq a)
  simp only [hc, bind_ok, alloc.vec.Vec.pop, bind_ok]
  repeat' (first | split | simp only [bind_ok] | exact ⟨_, rfl⟩)

theorem name_Name_parent_total (value : name.Name) :
    Total (name.Name.parent value) := by
  unfold Total
  rw [AuthzProof.nameParent]
  exact ⟨_, rfl⟩

theorem name_to_bytes_runs
    (parts : List name.Text) (acc : alloc.vec.Vec Std.U8)
    (hroom : acc.val.length + parts.length +
      (parts.map (fun part => part.val.length)).sum < UScalarTy.Usize.size) :
    ∃ out, Runs (fun (it, bytes) => name.Name.to_bytes_loop.body it bytes)
      (⟨parts⟩, acc) (parts.length + 1) (.ok out) := by
  induction parts generalizing acc with
  | nil =>
    exact ⟨acc, .done rfl⟩
  | cons part rest ih =>
    have hroom' : acc.val.length + rest.length +
        (rest.map (fun p => p.val.length)).sum < UScalarTy.Usize.size := by
      simp only [List.length_cons, List.map_cons, List.sum_cons] at hroom ⊢
      omega
    have hpart : part.val.length < UScalarTy.Usize.size := part.bound
    by_cases hempty : acc.val = []
    · have his : alloc.vec.Vec.is_empty acc = .ok true := by
        simp [alloc.vec.Vec.is_empty, hempty]
      have hacc1 : acc = alloc.vec.Vec.new Std.U8 := Slice.val_inj hempty
      subst hacc1
      have hext : alloc.vec.Vec.extend_from_slice core.clone.CloneU8
          (alloc.vec.Vec.new Std.U8) part = Result.ok part :=
        alloc.vec.Vec.extend_from_slice_of_identity (out := part)
          (fun x _ => rfl) (by simpa using hpart) (by simp)
      let next : alloc.vec.Vec Std.U8 := part
      have hstep : name.Name.to_bytes_loop.body ⟨part :: rest⟩
          (alloc.vec.Vec.new Std.U8) = .ok (.cont (⟨rest⟩, next)) := by
        simp only [name.Name.to_bytes_loop.body, IteratorSliceIter.next_cons,
          his, ite_true, AuthzProof.textAsBytes, bind_ok, hext]
        rfl
      have hroomNext : next.val.length + rest.length +
          (rest.map (fun p => p.val.length)).sum < UScalarTy.Usize.size := by
        simp only [next, alloc.vec.Vec.new_val, List.length_cons, List.map_cons,
          List.sum_cons, List.length_nil] at hroom ⊢
        omega
      obtain ⟨out, run⟩ := ih next hroomNext
      exact ⟨out, .cont hstep run⟩
    · have his : alloc.vec.Vec.is_empty acc = .ok false :=
        alloc.vec.Vec.is_empty_eq_ok_false_iff.mpr (List.length_pos_iff.mpr hempty)
      have hpushRoom : acc.val.length + 1 < UScalarTy.Usize.size := by
        simp only [List.length_cons, List.map_cons, List.sum_cons] at hroom
        omega
      let acc1 : alloc.vec.Vec Std.U8 :=
        ⟨acc.val ++ [⟨47, by decide⟩], by simpa using hpushRoom⟩
      have hpush : alloc.vec.Vec.push acc (⟨47, by decide⟩ : Std.U8) = .ok acc1 :=
        alloc.vec.Vec.push_of_lt acc _ hpushRoom
      have hacc1len : acc1.val.length = acc.val.length + 1 := by
        simp [acc1]
      have hextRoom : acc1.val.length + part.val.length < UScalarTy.Usize.size := by
        simp only [List.length_cons, List.map_cons, List.sum_cons] at hroom
        rw [hacc1len]
        omega
      let next : alloc.vec.Vec Std.U8 :=
        ⟨acc1.val ++ part.val, by
          have : (acc1.val ++ part.val).length < UScalarTy.Usize.size := by
            simpa [List.length_append] using hextRoom
          exact this⟩
      have hext : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 acc1 part =
          Result.ok next :=
        alloc.vec.Vec.extend_from_slice_of_identity (out := next)
          (fun x _ => rfl) hextRoom rfl
      have hstep : name.Name.to_bytes_loop.body ⟨part :: rest⟩ acc =
          .ok (.cont (⟨rest⟩, next)) := by
        simp only [name.Name.to_bytes_loop.body, IteratorSliceIter.next_cons,
          his, Bool.false_eq_true, ite_false, AuthzProof.textAsBytes, bind_ok,
          hpush, hext]
      have hacc2len : next.val.length = acc.val.length + 1 + part.val.length := by
        simp [next, hacc1len, List.length_append]
      have hroomNext : next.val.length + rest.length +
          (rest.map (fun p => p.val.length)).sum < UScalarTy.Usize.size := by
        simp only [List.length_cons, List.map_cons, List.sum_cons] at hroom ⊢
        rw [hacc2len]
        omega
      obtain ⟨out, run⟩ := ih next hroomNext
      exact ⟨out, .cont hstep run⟩

/-- A sufficient capacity invariant for serializing a name. -/
def NameBytesRoom (value : name.Name) : Prop :=
  (value.segments.val.map (fun part => part.val.length)).sum +
    value.segments.val.length + 1 < UScalarTy.Usize.size

theorem name_to_bytes_total (value : name.Name) (h : NameBytesRoom value) :
    Total (name.Name.to_bytes value) := by
  unfold name.Name.to_bytes
  rw [AuthzProof.nameSegments, bind_ok, core.slice.iter.into_iter_eq_ok, bind_ok]
  have hroom : (alloc.vec.Vec.new Std.U8).val.length + value.segments.val.length +
      (value.segments.val.map (fun part => part.val.length)).sum < UScalarTy.Usize.size := by
    unfold NameBytesRoom at h
    simp only [alloc.vec.Vec.new_val, List.length_nil]
    omega
  obtain ⟨out, run⟩ := name_to_bytes_runs value.segments.val (alloc.vec.Vec.new Std.U8) hroom
  exact ⟨out, run.iterate_eq (Nat.le_refl _)⟩

theorem geometry_pattern_overlaps_total (p q : domain.Pattern) :
    ∃ b, domain.Pattern.overlaps p q = .ok b := by
  obtain ⟨b, hb, _⟩ := AuthzProof.Hierarchy.pattern_overlaps p q
  exact ⟨b, hb⟩

theorem pattern_matches_total (p : domain.Pattern) (s : name.Name) :
    ∃ b, domain.Pattern.matches p s = .ok b := by
  obtain ⟨b, hb, _⟩ := AuthzProof.Hierarchy.pattern_matches p s
  exact ⟨b, hb⟩

private theorem parent_patterns_inner_total (out : alloc.vec.Vec domain.Pattern)
    (parent : domain.Pattern) :
    ∀ j : Std.Usize, j.val ≤ out.val.length →
      Total (request.parent_patterns_loop0_loop0 out parent j) := by
  classical
  apply loop_total_index
    (fun j => request.parent_patterns_loop0_loop0.body out parent j)
    (fun j => j) out.len
  · intro x; simp [LoopBound.steps]
  · simpa [usize_size'] using out.bound
  · intro j hj
    unfold request.parent_patterns_loop0_loop0.body
    by_cases hlt : j < alloc.vec.Vec.len out
    · rw [ite_eq_left hlt]
      have hltv : j.val < out.val.length := hlt
      rw [vec_index_of_lt out j hltv]
      simp only [bind_ok]
      by_cases hlen : alloc.vec.Vec.len
          ((out.val[j.val]'hltv)).atoms =
          alloc.vec.Vec.len parent.atoms
      · rw [ite_eq_left hlen]
        obtain ⟨b, hb⟩ := geometry_pattern_overlaps_total (out.val[j.val]'hltv) parent
        rw [hb]
        simp only [bind_ok]
        cases b with
        | true => exact ⟨_, rfl⟩
        | false =>
          have hroom : j.val + 1 < UScalarTy.Usize.size := by
            have hbnd := out.bound
            rw [usize_size'] at hbnd ⊢
            omega
          rw [UScalar.add_of_lt j (⟨1, by decide⟩ : Std.Usize) hroom]
          exact ⟨_, rfl⟩
      · rw [ite_eq_right hlen]
        have hroom : j.val + 1 < UScalarTy.Usize.size := by
          have hbnd := out.bound
          rw [usize_size'] at hbnd ⊢
          omega
        rw [UScalar.add_of_lt j (⟨1, by decide⟩ : Std.Usize) hroom]
        exact ⟨_, rfl⟩
    · rw [ite_eq_right hlt]
      exact ⟨_, rfl⟩
  · intro j y hj hbody
    unfold request.parent_patterns_loop0_loop0.body at hbody
    by_cases hlt : j < alloc.vec.Vec.len out
    · rw [ite_eq_left hlt] at hbody
      have hltv : j.val < out.val.length := hlt
      rw [vec_index_of_lt out j hltv] at hbody
      simp only [bind_ok] at hbody
      by_cases hlen : alloc.vec.Vec.len (out.val[j.val]'hltv).atoms =
          alloc.vec.Vec.len parent.atoms
      · rw [ite_eq_left hlen] at hbody
        obtain ⟨b, hb⟩ := geometry_pattern_overlaps_total (out.val[j.val]'hltv) parent
        rw [hb] at hbody
        simp only [bind_ok] at hbody
        cases b with
        | true => simp at hbody
        | false =>
          have hroom : j.val + 1 < UScalarTy.Usize.size := by
            have hbnd := out.bound
            rw [usize_size'] at hbnd ⊢
            omega
          rw [UScalar.add_of_lt j (⟨1, by decide⟩ : Std.Usize) hroom] at hbody
          simp only [bind_ok] at hbody
          injection hbody with hcont
          injection hcont with hy
          rw [← hy]
          refine ⟨?_, rfl, hlt⟩
          change j.val + 1 ≤ out.val.length
          omega
      · rw [ite_eq_right hlen] at hbody
        have hroom : j.val + 1 < UScalarTy.Usize.size := by
          have hbnd := out.bound
          rw [usize_size'] at hbnd ⊢
          omega
        rw [UScalar.add_of_lt j (⟨1, by decide⟩ : Std.Usize) hroom] at hbody
        simp only [bind_ok] at hbody
        injection hbody with hcont
        injection hcont with hy
        rw [← hy]
        refine ⟨?_, rfl, hlt⟩
        change j.val + 1 ≤ out.val.length
        omega
    · rw [ite_eq_right hlt] at hbody
      simp at hbody
  · intro j hj; exact hj


/-- Conditional message-binding wrapper: the remaining helper-totality
    hypotheses are explicit rather than hidden. -/
theorem bind_message_with_aliases_total_explicit
    (method : descriptor.Method) (message : request.Message) (aliases : Slice alias.Alias)
    (hCollect : ∀ (r : descriptor.Requirement) (operation : alloc.vec.Vec request.Check)
        (items : alloc.vec.Vec request.Item)
        (parent_items : alloc.vec.Vec (Option request.Address)),
      Total (request.collect_requirement message method r operation items parent_items aliases))
    (hApplyWriter : ∀ (operation : alloc.vec.Vec request.Check)
        (items : alloc.vec.Vec request.Item)
        (parent_items : alloc.vec.Vec (Option request.Address)),
      Total (request.apply_writer message method operation items parent_items aliases))
    (hCollectPermission : ∀ (binding : descriptor.Binding)
        (permission : descriptor.Permission),
      Total (request.collect_permission message binding permission aliases))
    (hBatchHoisted : ∀ (m : descriptor.Method),
      Total (request.batch_hoisted_conflict message m))
    (hBatchInvalid : ∀ (m : descriptor.Method),
      Total (request.batch_items_invalid message m))
    (hHoistedAllow : ∀ (m : descriptor.Method),
      Total (request.hoisted_allow_missing message m))
    (hBatchPartial : ∀ (m : descriptor.Method),
      Total (request.batch_partial m message))
    (hFlag : ∀ (bytes : Slice Std.U8), Total (request.flag message bytes)) :
    Total (request.bind_message_with_aliases method message aliases) :=
  RequestTotalLaws.bind_message_with_aliases_total method message aliases hCollect
    hApplyWriter hCollectPermission hBatchHoisted hBatchInvalid hHoistedAllow
    hBatchPartial hFlag

/-- A decoder-result predicate: every successfully decoded message satisfies `P`. -/
def DecoderMessages (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (P : request.Message → Prop) : Prop :=
  (∀ (bytes : Slice Std.U8) (message : request.Message),
      request.binary.decode schema method bytes =
        Result.ok (core.result.Result.Ok message) → P message) ∧
  (∀ (bytes : Slice Std.U8) (message : request.Message),
      request.json.decode schema method bytes =
        Result.ok (core.result.Result.Ok message) → P message)

/-- Conditional totality of `bind_with_aliases` from decoder totality and
    binding totality on the invariant `P` of successfully decoded messages. -/
theorem bind_with_aliases_conditional
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (body : request.Body) (aliases : Slice alias.Alias)
    (P : request.Message → Prop)
    (hDec : DecoderMessages schema method P)
    (hBinary : ∀ bytes : Slice Std.U8,
      Total (request.binary.decode schema method bytes))
    (hJson : ∀ bytes : Slice Std.U8,
      Total (request.json.decode schema method bytes))
    (hBind : ∀ message : request.Message, P message →
      Total (request.bind_message_with_aliases method message aliases)) :
    Total (request.bind_with_aliases schema method body aliases) := by
  unfold Total
  cases body with
  | Protobuf bytes =>
    unfold request.bind_with_aliases
    dsimp only
    simp only [alloc.vec.Vec.deref_eq]
    obtain ⟨r, hr⟩ := hBinary bytes
    rw [hr]
    simp only [bind_ok]
    cases r with
    | Ok message =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨plan, hplan⟩ := hBind message (hDec.1 bytes message hr)
      rw [hplan]
      exact ⟨_, rfl⟩
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]
  | ProtoJson bytes =>
    unfold request.bind_with_aliases
    dsimp only
    simp only [alloc.vec.Vec.deref_eq]
    obtain ⟨r, hr⟩ := hJson bytes
    rw [hr]
    simp only [bind_ok]
    cases r with
    | Ok message =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨plan, hplan⟩ := hBind message (hDec.2 bytes message hr)
      rw [hplan]
      exact ⟨_, rfl⟩
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]

/-- Successful binding yields a `PlanBound` plan under the structural
    method and message-byte bounds, for both wire encodings. -/
theorem bind_with_aliases_ok_planBound
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (body : request.Body) (aliases : Slice alias.Alias)
    (B : Nat) (plan : request.Plan) (key : name.Text)
    (hBinaryMsg : ∀ (bytes : alloc.vec.Vec Std.U8) (message : request.Message),
      request.binary.decode schema method bytes =
        Result.ok (core.result.Result.Ok message) →
          RequestShape.MessageBytesBound B message)
    (hJSONMsg : ∀ (bytes : alloc.vec.Vec Std.U8) (message : request.Message),
      request.json.decode schema method bytes =
        Result.ok (core.result.Result.Ok message) →
          RequestShape.MessageBytesBound B message)
    (hB : B ≤ ServerCapacity.flowBound)
    (hbound : ServerCapacity.MethodBound method)
    (hroom : ServerCapacity.MethodRoom method)
    (hkey : server.method_key method = Result.ok key ∨
      key = ServerHelpers.methodKeySpec method)
    (hok : request.bind_with_aliases schema method body aliases =
      Result.ok (core.result.Result.Ok plan)) :
    ServerCapacity.PlanBound plan key :=
  AuthzProof.PlanShapeLaws.bind_with_aliases_planBound schema method body aliases
    B plan key hBinaryMsg hJSONMsg hB hbound hroom hkey hok

end AuthzProof.RequestBindComplete
