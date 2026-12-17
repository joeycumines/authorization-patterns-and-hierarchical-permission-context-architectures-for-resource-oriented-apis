module
public import AuthzProof.RequestTotalLaws
public import AuthzProof.ServerCapacity

/-! Structural byte bounds propagated through request binding. -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.RequestShape
open AuthzProof
open AuthzProof.RequestTotalLaws

def MessageBytesBound (B : Nat) (message : request.Message) : Prop :=
  ∀ row ∈ message.rows.val, ∀ field ∈ row.fields.val,
    ∀ value ∈ field.values.val,
      match value with
      | request.Value.Bytes bytes => bytes.val.length ≤ B
      | _ => True

private theorem row_field_mem (row : request.Row) (name1 : Slice Std.U8)
    {field : request.Field}
    (h : request.Row.field row name1 = .ok (some field)) :
    field ∈ row.fields.val := by
  unfold request.Row.field at h
  simp only [alloc.vec.Vec.deref_eq, core.slice.Slice.iter, bind_ok] at h
  let P : request.Field → Prop := fun f =>
    f.values.val ≠ [] ∧ f.name.val = name1.val
  have hempty : request.Row.field_loop.body name1 ⟨[]⟩ = .ok (.done none) := by
    simp [request.Row.field_loop.body, IteratorSliceIter.next_nil]
  have hhit : ∀ x xs, P x →
      request.Row.field_loop.body name1 ⟨x :: xs⟩ = .ok (.done (some x)) := by
    intro x xs hp
    rcases hp with ⟨hne, hnm⟩
    have his : alloc.vec.Vec.is_empty x.values = .ok false := by
      have : x.values.val.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
      simp [alloc.vec.Vec.is_empty, this]
    have hname : name.Text.is x.name name1 = .ok true := by
      rw [AuthzProof.textIs]
      simp [hnm]
    simp [request.Row.field_loop.body, IteratorSliceIter.next_cons, his, hname]
  have hskip : ∀ x xs, ¬ P x →
      request.Row.field_loop.body name1 ⟨x :: xs⟩ = .ok (.cont ⟨xs⟩) := by
    intro x xs hp
    by_cases his : alloc.vec.Vec.is_empty x.values = .ok true
    · have : x.values.val.isEmpty = true := by simpa [alloc.vec.Vec.is_empty] using his
      have hne : x.values.val = [] := List.isEmpty_iff.mp this
      have hnil : (alloc.vec.Vec.is_empty x.values) = .ok true := his
      simp [request.Row.field_loop.body, IteratorSliceIter.next_cons, hnil]
    · have hfalse : alloc.vec.Vec.is_empty x.values = .ok false := by
        cases hv : alloc.vec.Vec.is_empty x.values with
        | ok b =>
          cases b with
          | false => rfl
          | true => exact False.elim (his (by rw [hv]))
        | fail e => exact False.elim (alloc.vec.Vec.is_empty_ne_fail x.values e hv)
        | exhausted => exact False.elim (alloc.vec.Vec.is_empty_ne_exhausted x.values hv)
      have hne : x.values.val ≠ [] := by
        intro he
        have : x.values.val.isEmpty = true := List.isEmpty_iff.mpr he
        have hb : alloc.vec.Vec.is_empty x.values = .ok true := by simp [alloc.vec.Vec.is_empty, this]
        rw [hfalse] at hb; cases hb
      have hnameNe : name.Text.is x.name name1 = .ok false := by
        rw [AuthzProof.textIs]
        have hneq : x.name.val ≠ name1.val := by
          intro heq
          exact hp ⟨hne, heq⟩
        simp [hneq]
      simp [request.Row.field_loop.body, IteratorSliceIter.next_cons, hfalse, hnameNe]
  obtain ⟨value, hloop, lookup⟩ :=
    AuthzProof.Scan.lookup (fun it => request.Row.field_loop.body name1 it) P
      hempty hhit hskip row.fields.val
  have hloopEq : loop (fun it => request.Row.field_loop.body name1 it)
      (⟨row.fields.val⟩ : core.slice.iter.Iter request.Field) = .ok (some field) := by
    simpa [request.Row.field_loop] using h
  rw [hloop] at hloopEq
  have hEq : value = some field := Result.ok.inj hloopEq
  subst hEq
  have hfirst : AuthzProof.Scan.First P row.fields.val field := lookup
  exact AuthzProof.Scan.First.mem hfirst


def RowBytesBound (B : Nat) (row : request.Row) : Prop :=
  ∀ field ∈ row.fields.val, ∀ value ∈ field.values.val,
    match value with
    | request.Value.Bytes bytes => bytes.val.length ≤ B
    | _ => True

private theorem row_string_result_bound
    (row : request.Row) (name1 : name.Text) (B : Nat)
    (hrow : RowBytesBound B row) {text : name.Text}
    (h : request.Row.string row name1 = .ok (.Ok text)) :
    text.val.length ≤ B := by
  unfold request.Row.string at h
  simp only [name.Text.as_bytes, bind_ok, alloc.vec.Vec.deref] at h
  obtain ⟨o, ho⟩ := row_field_total row name1
  rw [ho] at h
  simp only [bind_ok] at h
  cases o with
  | none =>
    simp only [name.Text.Insts.CoreConvertFromShared0Str.from, core.str.Str.as_bytes,
      alloc.slice.Slice.to_vec, core.clone.CloneU8, alloc.vec.CloneVec.clone,
      bind_ok] at h
    injection h with htext
    have hempty : (Str.ofBytes []).bytes = text :=
      core.result.Result.Ok.inj htext
    have hval : (Str.ofBytes []).bytes.val = [] := rfl
    rw [← hempty, hval]
    simp
  | some field =>
    have hmem : field ∈ row.fields.val := row_field_mem row name1 ho
    by_cases hlen : alloc.vec.Vec.len field.values = (⟨1, by decide⟩ : Std.Usize)
    · have hb : (alloc.vec.Vec.len field.values != (⟨1, by decide⟩ : Std.Usize)) = false := by
        simp [hlen]
      simp only [hb, Bool.false_eq_true, ite_false] at h
      have hlenVal : field.values.val.length = 1 := by
        have := congrArg UScalar.val hlen; simpa [alloc.vec.Vec.len] using this
      have hpos : 0 < field.values.val.length := by omega
      have hidxEq : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Value)
          field.values (⟨0, by decide⟩ : Std.Usize) = .ok (field.values.val[0]'hpos) := by
        simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
          (Slice.index_usize_of_lt field.values.deref (⟨0, by decide⟩ : Std.Usize) hpos)
      rw [hidxEq] at h
      simp only [bind_ok] at h
      cases hv : (field.values.val[0]'hpos) with
      | Bytes bytes =>
        rw [hv] at h
        dsimp only at h
        cases hp : name.Text.parse bytes with
        | ok r =>
          cases r with
          | Ok value =>
            rw [hp] at h
            simp only [bind_ok] at h
            injection h with htext
            have htextEq : value = text := core.result.Result.Ok.inj htext
            have hval : value.val.length = bytes.val.length := by
              have spec := (AuthzProof.Utf8.parse_ok_iff bytes value).mp hp
              rw [spec.2]
            have hbound := hrow field hmem (field.values.val[0]'hpos)
              (List.getElem_mem hpos)
            rw [hv] at hbound
            rw [← htextEq, hval]
            exact hbound
          | Err e =>
            rw [hp] at h; simp at h
        | fail e =>
          rw [hp] at h; simp at h
        | exhausted =>
          rw [hp] at h; simp at h
      | Word w => rw [hv] at h; dsimp only at h; simp at h
      | Message m => rw [hv] at h; dsimp only at h; simp at h
    · have hb : (alloc.vec.Vec.len field.values != (⟨1, by decide⟩ : Std.Usize)) = true := by
        simp only [bne_iff_ne]
        intro heq; apply hlen; exact heq
      simp only [hb, ite_true] at h
      cases h

private theorem vec_index_ok_mem {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x) :
    x ∈ v.val := by
  rcases Slice.index_usize_eq_ok_iff.mp h with ⟨hlt, hx⟩
  rw [← hx]
  exact List.getElem_mem hlt

theorem row_string_bound
    (message : request.Message) (start : Std.Usize) (path : name.Text)
    (B : Nat) (hmsg : MessageBytesBound B message) {text : name.Text}
    (h : request.row_string message start path = .ok (.Ok text)) :
    text.val.length ≤ B := by
  unfold request.row_string at h
  cases hseg : request.split_segments path with
  | fail e => simp only [hseg] at h; cases h
  | exhausted => simp only [hseg] at h; cases h
  | ok segments =>
    rw [hseg] at h
    simp only [bind_ok] at h
    cases hb : alloc.vec.Vec.is_empty segments with
    | fail e => simp only [hb] at h; cases h
    | exhausted => simp only [hb] at h; cases h
    | ok b =>
      rw [hb] at h
      simp only [bind_ok] at h
      cases b with
      | true =>
        simp only [ite_true] at h
        cases hr : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Row)
            message.rows start with
        | fail e => simp only [hr] at h; cases h
        | exhausted => simp only [hr] at h; cases h
        | ok row =>
          rw [hr] at h
          simp only [bind_ok] at h
          have hrowMem : row ∈ message.rows.val := vec_index_ok_mem message.rows start hr
          have hrowB : RowBytesBound B row :=
            fun field hf value hv => hmsg row hrowMem field hf value hv
          exact row_string_result_bound row path B hrowB h
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        cases hp : request.path_rows_inclusive message start segments.deref with
        | fail e => simp only [hp] at h; cases h
        | exhausted => simp only [hp] at h; cases h
        | ok rows =>
          rw [hp] at h
          simp only [bind_ok] at h
          cases hne : (alloc.vec.Vec.len rows != (⟨1, by decide⟩ : Std.Usize)) with
          | false =>
            simp only [hne, Bool.false_eq_true, ite_false] at h
            cases hi1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
                rows (⟨0, by decide⟩ : Std.Usize) with
            | fail e => simp only [hi1] at h; cases h
            | exhausted => simp only [hi1] at h; cases h
            | ok i1 =>
              rw [hi1] at h
              simp only [bind_ok] at h
              cases hir : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Row)
                  message.rows i1 with
              | fail e => simp only [hir] at h; cases h
              | exhausted => simp only [hir] at h; cases h
              | ok row =>
                rw [hir] at h
                simp only [bind_ok] at h
                have hrowMem : row ∈ message.rows.val := vec_index_ok_mem message.rows i1 hir
                cases hs : (alloc.vec.Vec.len segments - (⟨1, by decide⟩ : Std.Usize)) with
                | ok i3 =>
                  rw [hs] at h
                  simp only [bind_ok] at h
                  cases hsg : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Segment)
                      segments i3 with
                  | fail e => simp only [hsg] at h; cases h
                  | exhausted => simp only [hsg] at h; cases h
                  | ok seg =>
                    rw [hsg] at h
                    simp only [bind_ok] at h
                    have hrowB : RowBytesBound B row :=
                      fun field hf value hv => hmsg row hrowMem field hf value hv
                    exact row_string_result_bound row seg.name B hrowB h
                | fail e => simp only [hs] at h; cases h
                | exhausted => simp only [hs] at h; cases h
          | true =>
            simp only [hne, ite_true] at h
            cases hb1 : alloc.vec.Vec.is_empty rows with
            | fail e => simp only [hb1] at h; cases h
            | exhausted => simp only [hb1] at h; cases h
            | ok b1 =>
              rw [hb1] at h
              simp only [bind_ok] at h
              cases b1 with
              | true =>
                simp only [ite_true] at h
                rw [AuthzProof.textFrom] at h
                simp only [bind_ok] at h
                injection h with htext
                have hempty : (Str.ofBytes []).bytes = text :=
                  core.result.Result.Ok.inj htext
                have hval : (Str.ofBytes []).bytes.val = [] := rfl
                rw [← hempty, hval]
                simp
              | false => simp at h

theorem parse_text_opt_bound (bytes : Slice Std.U8) (B : Nat)
    (hb : bytes.val.length ≤ B) {text : name.Text}
    (h : request.parse_text_opt bytes = .ok (some text)) :
    text.val.length ≤ B := by
  unfold request.parse_text_opt at h
  cases hp : name.Text.parse bytes with
  | ok r =>
    rw [hp] at h
    simp only [bind_ok] at h
    cases r with
    | Ok value =>
      injection h with hsome
      have hv : value = text := Option.some.inj hsome
      have spec := (AuthzProof.Utf8.parse_ok_iff bytes value).mp hp
      rw [← hv, spec.2]
      exact hb
    | Err e => simp at h
  | fail e => rw [hp] at h; simp at h
  | exhausted => rw [hp] at h; simp at h

theorem field_text_bound (field : request.Field) (B : Nat)
    (hfield : ∀ value ∈ field.values.val,
      match value with
      | request.Value.Bytes bytes => bytes.val.length ≤ B
      | _ => True)
    {text : name.Text} (h : request.field_text field = .ok (some text)) :
    text.val.length ≤ B := by
  unfold request.field_text at h
  by_cases hlen : alloc.vec.Vec.len field.values = (⟨1, by decide⟩ : Std.Usize)
  · have hb : (alloc.vec.Vec.len field.values != (⟨1, by decide⟩ : Std.Usize)) = false := by
      simp [hlen]
    simp only [hb, Bool.false_eq_true, ite_false] at h
    have hlenVal : field.values.val.length = 1 := by
      have := congrArg UScalar.val hlen; simpa [alloc.vec.Vec.len] using this
    have hpos : 0 < field.values.val.length := by omega
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Value)
        field.values (⟨0, by decide⟩ : Std.Usize) = .ok (field.values.val[0]'hpos) := by
      simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
        (Slice.index_usize_of_lt field.values.deref (⟨0, by decide⟩ : Std.Usize) hpos)
    rw [hidx] at h
    simp only [bind_ok] at h
    cases hv : (field.values.val[0]'hpos) with
    | Bytes bytes =>
      rw [hv] at h
      dsimp only at h
      have hval : bytes.val.length ≤ B := by
        have := hfield (field.values.val[0]'hpos) (List.getElem_mem hpos)
        rw [hv] at this
        exact this
      exact parse_text_opt_bound bytes.deref B (by simpa using hval) h
    | Word w => rw [hv] at h; simp at h
    | Message m => rw [hv] at h; simp at h
  · have hb : (alloc.vec.Vec.len field.values != (⟨1, by decide⟩ : Std.Usize)) = true := by
      simp only [bne_iff_ne]; intro heq; exact hlen heq
    simp only [hb, ite_true] at h
    cases h

private def parentNameBytes : Slice Std.U8 :=
  Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [
    (⟨112, by decide⟩ : Std.U8), (⟨97, by decide⟩ : Std.U8),
    (⟨114, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8),
    (⟨110, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8)])

private theorem empty_text_bound (B : Nat) {text : name.Text}
    (h : name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes []) = .ok text) :
    text.val.length ≤ B := by
  rw [AuthzProof.textFrom] at h
  simp only [Result.ok.injEq] at h
  rw [← h]
  have hval : (Str.ofBytes []).bytes.val = [] := rfl
  rw [hval]
  simp

private theorem bind_ok_decomp {α β : Type} {r : Result α} {k : α → Result β} {v : β}
    (h : Aeneas.Bounded.bind r k = .ok v) : ∃ x, r = .ok x ∧ k x = .ok v := by
  cases r with
  | ok x => exact ⟨x, rfl, h⟩
  | fail e => simp [Aeneas.Bounded.bind] at h
  | exhausted => simp [Aeneas.Bounded.bind] at h

theorem top_parent_text_bound (message : request.Message) (B : Nat)
    (hmsg : MessageBytesBound B message)
    {text : name.Text} (h : request.top_parent_text message = .ok (some text)) :
    text.val.length ≤ B := by
  unfold request.top_parent_text at h
  cases hr : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Row)
      message.rows (⟨0, by decide⟩ : Std.Usize) with
  | fail e => simp only [hr] at h; cases h
  | exhausted => simp only [hr] at h; cases h
  | ok row =>
    rw [hr] at h
    simp only [bind_ok] at h
    obtain ⟨slice, hslice, h1⟩ := bind_ok_decomp h
    have hsliceEq : (Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize) [
      (⟨112, by decide⟩ : Std.U8), (⟨97, by decide⟩ : Std.U8),
      (⟨114, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8),
      (⟨110, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8)]) : Slice Std.U8) = slice := by
      simpa [lift] using hslice
    obtain ⟨o, ho, h2⟩ := bind_ok_decomp h1
    have hrowMem : row ∈ message.rows.val := vec_index_ok_mem message.rows _ hr
    cases o with
    | none => simp at h2
    | some field =>
      have hfieldMem : field ∈ row.fields.val := row_field_mem row slice ho
      have hfield : ∀ value ∈ field.values.val,
          match value with
          | request.Value.Bytes bytes => bytes.val.length ≤ B
          | _ => True :=
        fun value hv => hmsg row hrowMem field hfieldMem value hv
      exact field_text_bound field B hfield h2

theorem scalar_item_bound (message : request.Message) (container : name.Text)
    (index : Std.Usize) (B : Nat) (hmsg : MessageBytesBound B message)
    {text : name.Text} (h : request.scalar_item message container index = .ok (some text)) :
    text.val.length ≤ B := by
  unfold request.scalar_item at h
  obtain ⟨o, ho, h1⟩ := bind_ok_decomp h
  cases o with
  | none => simp at h1
  | some fieldIndex =>
    obtain ⟨row, hrow, h2⟩ := bind_ok_decomp h1
    obtain ⟨field, hfield, h3⟩ := bind_ok_decomp h2
    have hrowMem : row ∈ message.rows.val := vec_index_ok_mem message.rows _ hrow
    have hfieldMem : field ∈ row.fields.val := vec_index_ok_mem row.fields fieldIndex hfield
    by_cases hge : index >= alloc.vec.Vec.len field.values
    · simp only [hge, ite_true] at h3
      simp at h3
    · simp only [hge, ite_false] at h3
      obtain ⟨value, hvalue, h4⟩ := bind_ok_decomp h3
      have hvalueMem : value ∈ field.values.val :=
        vec_index_ok_mem field.values index hvalue
      cases value with
      | Bytes bytes =>
        dsimp only at h4
        have hbytes : bytes.deref.val.length ≤ B := by
          have := hmsg row hrowMem field hfieldMem (request.Value.Bytes bytes) hvalueMem
          simpa using this
        exact parse_text_opt_bound bytes.deref B hbytes h4
      | Word w => simp at h4
      | Message m => simp at h4

theorem row_string_or_empty_bound (message : request.Message) (row : Std.Usize)
    (path : name.Text) (B : Nat) (hmsg : MessageBytesBound B message)
    {text : name.Text} (h : request.row_string_or_empty message row path = .ok text) :
    text.val.length ≤ B := by
  unfold request.row_string_or_empty at h
  obtain ⟨r, hr, h1⟩ := bind_ok_decomp h
  cases r with
  | Ok value =>
    simp only at h1
    injection h1 with hv
    subst hv
    exact row_string_bound message row path B hmsg hr
  | Err e =>
    simp only at h1
    exact empty_text_bound B h1


private theorem text_from_empty_bound (B : Nat) {text : name.Text}
    {empty : Str} (hempty : empty.bytes.val = [])
    (h : name.Text.Insts.CoreConvertFromShared0Str.from empty = .ok text) :
    text.val.length ≤ B := by
  rw [AuthzProof.textFrom] at h
  simp only [Result.ok.injEq] at h
  rw [← h, hempty]
  simp

private theorem fallback_match_bound (message : request.Message) (method : descriptor.Method)
    (binding : descriptor.Binding) (B : Nat) (hmsg : MessageBytesBound B message)
    {empty : Str} (hempty : empty.bytes.val = []) {text : name.Text}
    (h : (do
      let b1 ←
        match binding.target with
        | descriptor.Target.Root => Result.ok false
        | descriptor.Target.Resource _ => Result.ok false
        | descriptor.Target.Parent _ => Result.ok true
        | descriptor.Target.ParentOf _ => Result.ok false
      if b1
      then
        match method.batch with
        | none => name.Text.Insts.CoreConvertFromShared0Str.from empty
        | some batch =>
          let b2 := core.option.Option.is_some batch.parent
          if b2
          then
            let o1 ← request.top_parent_text message
            match o1 with
            | none => name.Text.Insts.CoreConvertFromShared0Str.from empty
            | some top => Result.ok top
          else name.Text.Insts.CoreConvertFromShared0Str.from empty
      else name.Text.Insts.CoreConvertFromShared0Str.from empty) = .ok text) :
    text.val.length ≤ B := by
  cases hb : binding.target with
  | Root =>
    rw [hb] at h
    simp only [bind_ok, Bool.false_eq_true, ite_false] at h
    exact text_from_empty_bound B hempty h
  | Resource path =>
    rw [hb] at h
    simp only [bind_ok, Bool.false_eq_true, ite_false] at h
    exact text_from_empty_bound B hempty h
  | ParentOf path =>
    rw [hb] at h
    simp only [bind_ok, Bool.false_eq_true, ite_false] at h
    exact text_from_empty_bound B hempty h
  | Parent path =>
    rw [hb] at h
    simp only [bind_ok, ite_true] at h
    cases hm : method.batch with
    | none =>
      simp only [hm] at h
      exact text_from_empty_bound B hempty h
    | some batch =>
      simp only [hm] at h
      cases hp : core.option.Option.is_some batch.parent with
      | false =>
        simp only [hp, Bool.false_eq_true, ite_false] at h
        exact text_from_empty_bound B hempty h
      | true =>
        simp only [hp, ite_true] at h
        obtain ⟨o1, ho1, h2⟩ := bind_ok_decomp h
        cases o1 with
        | none => exact text_from_empty_bound B hempty h2
        | some top =>
          simp only at h2
          injection h2 with htop
          subst htop
          exact top_parent_text_bound message B hmsg ho1

theorem binding_supplied_bound (message : request.Message) (method : descriptor.Method)
    (binding : descriptor.Binding) (container : name.Text) (index : Std.Usize)
    (path : name.Text) (B : Nat) (hmsg : MessageBytesBound B message)
    {text : name.Text}
    (h : request.binding_supplied message method binding container index path = .ok text) :
    text.val.length ≤ B := by
  unfold request.binding_supplied at h
  obtain ⟨item_path, _hitem_path, h1⟩ := bind_ok_decomp h
  obtain ⟨bitem, _hbitem, h2⟩ := bind_ok_decomp h1
  cases bitem with
  | true =>
    simp only [ite_true] at h2
    obtain ⟨o, ho, h3⟩ := bind_ok_decomp h2
    cases o with
    | none =>
      exact fallback_match_bound message method binding B hmsg (by rfl) h3
    | some value =>
      simp only at h3
      injection h3 with hv
      subst hv
      exact scalar_item_bound message container index B hmsg ho
  | false =>
    simp only at h2
    obtain ⟨o, ho, h3⟩ := bind_ok_decomp h2
    cases o with
    | none =>
      exact fallback_match_bound message method binding B hmsg (by rfl) h3
    | some row =>
      obtain ⟨r, hr, h4⟩ := bind_ok_decomp h3
      cases r with
      | Ok value =>
        obtain ⟨bval, hbval, h5⟩ := bind_ok_decomp h4
        cases bval with
        | true =>
          simp only [ite_true] at h5
          exact fallback_match_bound message method binding B hmsg (by rfl) h5
        | false =>
          injection h5 with hv
          subst hv
          exact row_string_bound message row item_path B hmsg hr
      | Err e =>
        exact fallback_match_bound message method binding B hmsg (by rfl) h4

theorem permission_clone_id (permission : descriptor.Permission) :
    descriptor.Permission.Insts.CoreCloneClone.clone permission = .ok permission := by
  unfold descriptor.Permission.Insts.CoreCloneClone.clone
  cases permission with
  | mk key resource_type operation cls explicit =>
    simp only [AuthzProof.textClone, descriptor.AccessClass.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneBool.clone, lift, bind_ok]

theorem target_clone_id (target : descriptor.Target) :
    descriptor.Target.Insts.CoreCloneClone.clone target = .ok target := by
  cases target with
  | Root => rfl
  | Resource path =>
    unfold descriptor.Target.Insts.CoreCloneClone.clone
    simp only [AuthzProof.textClone, bind_ok]
  | Parent path =>
    unfold descriptor.Target.Insts.CoreCloneClone.clone
    simp only [AuthzProof.textClone, bind_ok]
  | ParentOf path =>
    unfold descriptor.Target.Insts.CoreCloneClone.clone
    simp only [AuthzProof.textClone, bind_ok]

private theorem name_root_ok :
    name.Name.root = .ok ⟨alloc.vec.Vec.new name.Text⟩ := rfl

private theorem checked_finish (target : descriptor.Target)
    (permission : descriptor.Permission) (supplied : name.Text)
    (located : request.Address) (check : request.Check)
    (h : Result.ok ({ permission := permission, target := target, supplied := supplied, address := located } : request.Check) = Result.ok check) :
    check.permission = permission ∧ check.supplied = supplied := by
  injection h with hcheck
  subst hcheck
  exact ⟨rfl, rfl⟩

private theorem finish_locate_props (binding : descriptor.Binding)
    (permission : descriptor.Permission) (supplied effective : name.Text)
    (check : request.Check)
    (h : (match binding.target with
      | descriptor.Target.Root => do
        let n ← name.Name.root
        let p ← descriptor.Permission.Insts.CoreCloneClone.clone permission
        let t1 ← descriptor.Target.Insts.CoreCloneClone.clone descriptor.Target.Root
        Result.ok ({ permission := p, target := t1, supplied := supplied, address := request.Address.Concrete n } : request.Check)
      | descriptor.Target.Resource _ => do
        let located1 ← request.locate binding effective
        let p ← descriptor.Permission.Insts.CoreCloneClone.clone permission
        let t1 ← descriptor.Target.Insts.CoreCloneClone.clone binding.target
        Result.ok ({ permission := p, target := t1, supplied := supplied, address := located1 } : request.Check)
      | descriptor.Target.Parent _ => do
        let located1 ← request.locate binding effective
        let p ← descriptor.Permission.Insts.CoreCloneClone.clone permission
        let t1 ← descriptor.Target.Insts.CoreCloneClone.clone binding.target
        Result.ok ({ permission := p, target := t1, supplied := supplied, address := located1 } : request.Check)
      | descriptor.Target.ParentOf _ => do
        let patterns ← request.parent_patterns binding.patterns
        let a ← request.locate binding effective
        let located1 ← request.parent_of_address a patterns
        let p ← descriptor.Permission.Insts.CoreCloneClone.clone permission
        let t1 ← descriptor.Target.Insts.CoreCloneClone.clone binding.target
        Result.ok ({ permission := p, target := t1, supplied := supplied, address := located1 } : request.Check)) = .ok check) :
    check.permission = permission ∧ check.supplied = supplied := by
  cases ht : binding.target with
  | Root =>
    rw [ht] at h
    simp only [name_root_ok, bind_ok, permission_clone_id, target_clone_id] at h
    exact checked_finish _ permission supplied _ check h
  | Resource path =>
    rw [ht] at h
    obtain ⟨located, hloc, h1⟩ := bind_ok_decomp h
    simp only [permission_clone_id, target_clone_id, bind_ok] at h1
    exact checked_finish _ permission supplied located check h1
  | Parent path =>
    rw [ht] at h
    obtain ⟨located, hloc, h1⟩ := bind_ok_decomp h
    simp only [permission_clone_id, target_clone_id, bind_ok] at h1
    exact checked_finish _ permission supplied located check h1
  | ParentOf path =>
    rw [ht] at h
    obtain ⟨patterns, hpat, h1⟩ := bind_ok_decomp h
    obtain ⟨a, ha, h2⟩ := bind_ok_decomp h1
    obtain ⟨located, hloc, h3⟩ := bind_ok_decomp h2
    simp only [permission_clone_id, target_clone_id, bind_ok] at h3
    exact checked_finish _ permission supplied located check h3

theorem bind_one_props (message : request.Message) (binding : descriptor.Binding)
    (permission : descriptor.Permission) (supplied : name.Text)
    (aliases : Slice alias.Alias) (check : request.Check)
    (h : request.bind_one message binding permission supplied aliases = .ok check) :
    check.permission = permission ∧ check.supplied = supplied := by
  unfold request.bind_one at h
  simp only [AuthzProof.textClone, bind_ok, name.Text.as_bytes,
    alloc.vec.Vec.deref] at h
  obtain ⟨o, ho, h1⟩ := bind_ok_decomp h
  cases o with
  | none => exact finish_locate_props binding permission supplied supplied check h1
  | some found =>
    cases hr : found.resolved with
    | none =>
      simp only [hr] at h1
      exact finish_locate_props binding permission supplied supplied check h1
    | some canonical =>
      simp only [hr] at h1
      obtain ⟨v, hv, h2⟩ := bind_ok_decomp h1
      obtain ⟨r, hrp, h3⟩ := bind_ok_decomp h2
      cases r with
      | Ok effective =>
        exact finish_locate_props binding permission supplied effective check h3
      | Err error =>
        exact finish_locate_props binding permission supplied supplied check h3

theorem collect_permission_check_bound (message : request.Message)
    (binding : descriptor.Binding) (permission : descriptor.Permission)
    (aliases : Slice alias.Alias) (B : Nat) (hmsg : MessageBytesBound B message)
    {check : request.Check}
    (h : request.collect_permission message binding permission aliases = .ok check) :
    check.permission.key.val.length = permission.key.val.length ∧
      check.supplied.val.length ≤ B := by
  unfold request.collect_permission at h
  cases ht : binding.target with
  | Root =>
    rw [ht] at h
    simp only [permission_clone_id, AuthzProof.textFrom, name_root_ok, bind_ok] at h
    injection h with hcheck
    subst hcheck
    constructor
    · rfl
    · have hval : (Str.ofBytes []).bytes.val = [] := rfl
      rw [hval]
      simp
  | Resource path =>
    rw [ht] at h
    obtain ⟨supplied, hsup, h1⟩ := bind_ok_decomp h
    have hprops := bind_one_props message binding permission supplied aliases check h1
    refine ⟨?_, ?_⟩
    · rw [hprops.1]
    · rw [hprops.2]
      exact row_string_or_empty_bound message (⟨0, by decide⟩ : Std.Usize) path B hmsg hsup
  | Parent path =>
    rw [ht] at h
    obtain ⟨supplied, hsup, h1⟩ := bind_ok_decomp h
    have hprops := bind_one_props message binding permission supplied aliases check h1
    refine ⟨?_, ?_⟩
    · rw [hprops.1]
    · rw [hprops.2]
      exact row_string_or_empty_bound message (⟨0, by decide⟩ : Std.Usize) path B hmsg hsup
  | ParentOf path =>
    rw [ht] at h
    obtain ⟨supplied, hsup, h1⟩ := bind_ok_decomp h
    have hprops := bind_one_props message binding permission supplied aliases check h1
    refine ⟨?_, ?_⟩
    · rw [hprops.1]
    · rw [hprops.2]
      exact row_string_or_empty_bound message (⟨0, by decide⟩ : Std.Usize) path B hmsg hsup

end AuthzProof.RequestShape
