module
public import AuthzProof.RequestTotalComplete
public import AuthzProof.CatalogSize

/-! Unconditional totality of the binary application request decoder. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
open AuthzProof.RequestTotalLaws
open AuthzProof.RequestTotalComplete

namespace AuthzProof.RequestBinaryComplete

set_option maxHeartbeats 4000000

private theorem mem_list_set_bin {α : Type} {l : List α} {i : Nat} {x y : α}
    (h : y ∈ l.set i x) : y = x ∨ y ∈ l := by
  rw [List.mem_iff_getElem] at h
  obtain ⟨j, hj, hget⟩ := h
  rw [List.length_set] at hj
  rw [List.getElem_set (by rw [List.length_set]; exact hj)] at hget
  by_cases hij : i = j
  · rw [show (if i = j then x else l[j]) = x from by simp [hij]] at hget
    exact .inl hget.symm
  · rw [show (if i = j then x else l[j]) = l[j] from by simp [hij]] at hget
    exact .inr (List.mem_iff_getElem.mpr ⟨j, hj, hget⟩)

private theorem list_mem_le_sum_bin {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · simp only [List.sum_cons]; omega
    · have := ih ht; simp only [List.sum_cons]; omega

private theorem fieldWeight_le_rowWeight_bin {r : request.Row} {f : request.Field}
    (hf : f ∈ r.fields.val) : fieldWeight f ≤ rowWeight r := by
  unfold rowWeight
  have hmem : fieldWeight f ∈ r.fields.val.map fieldWeight :=
    List.mem_map.mpr ⟨f, hf, rfl⟩
  have := list_mem_le_sum_bin hmem
  omega

private theorem field_values_len_le_rowWeight_bin {r : request.Row} {f : request.Field}
    (hf : f ∈ r.fields.val) : f.values.val.length ≤ rowWeight r := by
  have h := fieldWeight_le_rowWeight_bin hf
  unfold fieldWeight at h
  omega

private theorem field_occ_le_rowWeight_bin {r : request.Row} {f : request.Field}
    (hf : f ∈ r.fields.val) : f.occurrences.val ≤ rowWeight r := by
  have h := fieldWeight_le_rowWeight_bin hf
  unfold fieldWeight at h
  omega

private theorem rowWeight_le_rowsWeight_bin {rows : alloc.vec.Vec request.Row} {r : request.Row}
    (hr : r ∈ rows.val) : rowWeight r ≤ rowsWeight rows := by
  unfold rowsWeight
  have hmem : rowWeight r ∈ rows.val.map rowWeight :=
    List.mem_map.mpr ⟨r, hr, rfl⟩
  have := list_mem_le_sum_bin hmem
  omega

private theorem rowsWeight_le_decoderWeight_bin (d : request.binary.Decoder) :
    rowsWeight d.rows ≤ decoderWeight d := by
  unfold decoderWeight; omega

private theorem vec_index_mut_of_lt_bin {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      Result.ok (v.val[i.val]'h, v.set i) := by
  simpa [alloc.vec.Vec.index_mut, alloc.vec.Vec.deref,
    core.slice.index.SliceIndexUsizeSlice] using
    (Slice.index_mut_usize_of_lt v.deref i h)

private theorem list_map_sum_set_le_add_bin {α : Type} (f : α → Nat)
    (l : List α) (i : Nat) (x : α) (h : i < l.length)
    (hx : f x ≤ f (l[i]'h) + 1) :
    ((l.set i x).map f).sum ≤ (l.map f).sum + 1 := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero =>
      have hx0 : f x ≤ f a + 1 := by simpa using hx
      simp only [List.set, List.map_cons, List.sum_cons]
      omega
    | succ i =>
      simp only [List.set, List.map_cons, List.sum_cons]
      have hi : i < t.length := Nat.succ_lt_succ_iff.mp h
      have hx' : f x ≤ f (t[i]'hi) + 1 := by
        have h' := hx; simp only [List.getElem_cons_succ] at h'; exact h'
      have hle := ih i hi hx'
      omega

private theorem rowsWeight_set_le_add_bin (rows : alloc.vec.Vec request.Row) (i : Std.Usize)
    (newRow : request.Row) (h : i.val < rows.val.length)
    (hrow : rowWeight newRow ≤ rowWeight (rows.val[i.val]'h) + 1) :
    rowsWeight (rows.set i newRow) ≤ rowsWeight rows + 1 := by
  unfold rowsWeight
  simp only [Slice.set]
  have hlen : (rows.val.set i.val newRow).length = rows.val.length := List.length_set
  have hsum := list_map_sum_set_le_add_bin rowWeight rows.val i.val newRow h hrow
  rw [hlen]
  omega

private theorem rowsWeight_push_le_add_bin (rows : alloc.vec.Vec request.Row)
    (newRow : request.Row) (out : alloc.vec.Vec request.Row)
    (hpush : alloc.vec.Vec.push rows newRow = .ok out)
    (hnew : rowWeight newRow = 0) :
    rowsWeight out ≤ rowsWeight rows + 1 := by
  rw [alloc.vec.Vec.push_eq_ok_iff] at hpush
  unfold rowsWeight
  have hval : out.val = rows.val ++ [newRow] := hpush
  rw [hval]
  simp only [List.length_append, List.length_cons, List.length_nil,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  omega

private theorem row_children_mono_bin {n m : Nat} (h : n ≤ m) {r : request.Row}
    (hc : RowChildren n r) : RowChildren m r := by
  intro f hf v hv
  have hc' := hc f hf v hv
  cases v with
  | Message child =>
    simp only [ValueChildBound] at hc' ⊢
    omega
  | Bytes _ => trivial
  | Word _ => trivial

private theorem rows_children_set_row_bin (rows : alloc.vec.Vec request.Row)
    (i : Std.Usize) (newRow : request.Row)
    (h : ∀ r ∈ rows.val, RowChildren rows.val.length r)
    (hnew : RowChildren rows.val.length newRow) :
    ∀ r ∈ (rows.set i newRow).val,
      RowChildren (rows.set i newRow).val.length r := by
  intro r hr
  have hlen : (rows.set i newRow).val.length = rows.val.length := by
    simp [Slice.set, List.length_set]
  rw [hlen]
  have hr' : r ∈ rows.val.set i.val newRow := hr
  rcases mem_list_set_bin hr' with rfl | hold
  · exact hnew
  · exact h r hold

private theorem rows_children_push_row_bin (rows : alloc.vec.Vec request.Row)
    (newRow : request.Row) (out : alloc.vec.Vec request.Row)
    (hpush : alloc.vec.Vec.push rows newRow = .ok out)
    (h : ∀ r ∈ rows.val, RowChildren rows.val.length r)
    (hnew : RowChildren (rows.val.length + 1) newRow) :
    ∀ r ∈ out.val, RowChildren out.val.length r := by
  rw [alloc.vec.Vec.push_eq_ok_iff] at hpush
  have houtLen : out.val.length = rows.val.length + 1 := by
    rw [hpush]; simp
  intro r hr
  rw [hpush] at hr
  have hrMem : r ∈ rows.val ++ [newRow] := hr
  rw [houtLen]
  rcases List.mem_append.mp hrMem with hold | hnewMem
  · exact row_children_mono_bin (Nat.le_succ _) (h r hold)
  · rcases List.mem_cons.mp hnewMem with rfl | hnil
    · exact hnew
    · simp at hnil

private theorem list_decomp_last_bin {α : Type} {l : List α} (hne : l ≠ []) :
    l = l.dropLast ++ [l.getLast hne] := by
  have hget : l.getLast? = some (l.getLast hne) := List.getLast?_eq_some_getLast hne
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hget
  have hdrop : l.dropLast = ys := by rw [hys, List.dropLast_concat]
  rw [hdrop]
  exact hys

private theorem frame_order_decomp_bin {ys : List request.binary.Frame}
    {f : request.binary.Frame}
    (ho : (ys ++ [f]).Pairwise (fun a b : request.binary.Frame => b.end.val ≤ a.end.val)) :
    ys.Pairwise (fun a b : request.binary.Frame => b.end.val ≤ a.end.val) ∧
      ∀ g ∈ ys, f.end.val ≤ g.end.val := by
  have hp := List.pairwise_append.mp ho
  refine ⟨hp.1, ?_⟩
  intro g hg
  exact hp.2.2 g hg f (List.mem_singleton_self f)

private theorem frame_order_push_bin {l : List request.binary.Frame}
    {x : request.binary.Frame}
    (ho : l.Pairwise (fun a b : request.binary.Frame => b.end.val ≤ a.end.val))
    (hlast : ∀ y, l.getLast? = some y → x.end.val ≤ y.end.val) :
    (l ++ [x]).Pairwise (fun a b : request.binary.Frame => b.end.val ≤ a.end.val) := by
  rw [List.pairwise_append]
  refine ⟨ho, by simp, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst b
  by_cases hne : l = []
  · subst l; simp at ha
  · have hdec := list_decomp_last_bin hne
    have hlastSome : l.getLast? = some (l.getLast hne) := List.getLast?_eq_some_getLast hne
    have hxle := hlast _ hlastSome
    have hpair := frame_order_decomp_bin (ys := l.dropLast) (f := l.getLast hne)
      (hdec ▸ ho)
    have ha' : a ∈ l.dropLast ++ [l.getLast hne] := hdec ▸ ha
    rcases List.mem_append.mp ha' with haDrop | haLast
    · have := hpair.2 a haDrop
      omega
    · simp only [List.mem_singleton] at haLast
      subst a
      exact hxle

private theorem frame_order_top_le_bin {ys : List request.binary.Frame}
    {f : request.binary.Frame}
    (ho : (ys ++ [f]).Pairwise (fun a b : request.binary.Frame => b.end.val ≤ a.end.val))
    {g : request.binary.Frame} (hg : g ∈ ys ++ [f]) : f.end.val ≤ g.end.val := by
  rcases List.mem_append.mp hg with hys | hf
  · exact (frame_order_decomp_bin ho).2 g hys
  · simp only [List.mem_singleton] at hf
    subst g
    exact Nat.le_refl _

private theorem row_empty_eq :
    ∃ r : request.Row, request.binary.Row.empty = .ok r ∧
      r.fields.val = [] ∧ r.unknown = false ∧ rowWeight r = 0 :=
  binary_row_empty_spec


private def mkOcc (number : Std.U32) (encoding : Std.U8) (start : Std.Usize)
    (end_ : Std.Usize) (word : Std.U64) : request.binary.Occurrence :=
  { number := number, encoding := encoding, start := start, «end» := end_, word := word }

theorem binary_occurrence_total_props
    (bytes : Slice Std.U8) (offset endLimit : Std.Usize)
    (hoff : offset.val ≤ endLimit.val) (hend : endLimit.val ≤ bytes.val.length) :
    ∃ r : core.result.Result request.binary.Occurrence request.DecodeError,
      request.binary.occurrence bytes offset endLimit = .ok r ∧
      (match r with
       | .Ok item =>
           offset.val < item.start.val ∧
           offset.val < item.end.val ∧
           item.start.val ≤ item.end.val ∧
           item.end.val ≤ endLimit.val ∧
           item.encoding.val < 8
       | .Err _ => True) := by
  classical
  unfold request.binary.occurrence
  obtain ⟨message, tail1, hsplit1, hcat1, hlen1⟩ :=
    split_at_spec bytes endLimit hend
  rw [hsplit1]
  simp only [bind_ok]
  have hoff_message : offset.val ≤ message.val.length := by rw [hlen1]; exact hoff
  obtain ⟨front, remaining, hsplit2, hcat2, hlen2⟩ :=
    split_at_spec message offset hoff_message
  rw [hsplit2]
  simp only [bind_ok]
  have hremLen : remaining.val.length = endLimit.val - offset.val := by
    have hlen := congrArg List.length hcat2
    simp only [List.length_append, hlen2, hlen1] at hlen
    omega
  obtain ⟨tr, htag, htagSpec⟩ := AuthzProof.Field.tag_total remaining
  rw [htag]
  cases tr with
  | Err _ => exact ⟨.Err .Malformed, rfl, trivial⟩
  | Ok p =>
    simp only [bind_ok]
    rcases p with ⟨width, tag⟩
    obtain ⟨wle, whead, htlow, hthigh⟩ := wire_tag_ok_props remaining htag
    have hwidthPos : 0 < width.val := by
      have ht : AuthzProof.Field.Tag remaining.val (.Ok (width, tag)) :=
        (AuthzProof.Field.tag_iff remaining (.Ok (width, tag))).mp htag
      cases ht with
      | valid spelling header =>
        exact (AuthzProof.Varint.Spelling.consumption (p := 0) spelling (by decide)).1
    obtain ⟨tail2, rest, hsplit3, hcat3, hlen3⟩ :=
      split_at_spec remaining width (by omega)
    rw [hsplit3]
    simp only [bind_ok]
    have hrestLen : rest.val.length = endLimit.val - offset.val - width.val := by
      have hlen := congrArg List.length hcat3
      simp only [List.length_append, hlen3, hremLen] at hlen
      omega
    let modVal : Std.U64 := ⟨tag.val % 8, Nat.lt_of_le_of_lt (Nat.mod_le ..) tag.bound⟩
    have hmodEq : tag % (⟨8, by decide⟩ : Std.U64) = Result.ok modVal :=
      UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩
    rw [hmodEq]
    simp only [bind_ok]
    let enc : Std.U8 := UScalar.cast .U8 modVal
    have hstartRoom : offset.val + width.val < UScalarTy.Usize.size := by
      have hb := bytes.bound; omega
    obtain ⟨start, hstartEq, hstartVal⟩ := usize_add_val_ok offset width hstartRoom
    have hstartLeEnd : start.val ≤ endLimit.val := by rw [hstartVal]; omega
    rw [hstartEq]
    simp only [bind_ok]
    have hdefault : ∀ (c : Std.U8), c.val ≠ 2 → c.val ≠ 3 → c.val ≠ 4 → c.val < 8 →
        ∃ r : core.result.Result request.binary.Occurrence request.DecodeError,
          ((do
            let r1 ← request.binary.word rest c
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let (size, word) := val
              let i1 ← tag / (⟨8, by decide⟩ : Std.U64)
              let i2 ← lift (UScalar.cast .U32 i1)
              let i3 ← start + size
              Result.ok (core.result.Result.Ok (mkOcc i2 c start i3 word))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                request.binary.Occurrence (core.convert.FromSame request.DecodeError) residual)
            : Result (core.result.Result request.binary.Occurrence request.DecodeError)) =
            Result.ok r ∧
          (match r with
           | .Ok item =>
               offset.val < item.start.val ∧ offset.val < item.end.val ∧
               item.start.val ≤ item.end.val ∧ item.end.val ≤ endLimit.val ∧
               item.encoding.val < 8
           | .Err _ => True) := by
      intro c hc2 hc3 hc4 hclt
      rcases c with ⟨v, hv⟩
      let c' : Std.U8 := { val := v, bound := hv }
      have hvLt : v < 8 := hclt
      have hv2 : v ≠ 2 := hc2
      have hv3 : v ≠ 3 := hc3
      have hv4 : v ≠ 4 := hc4
      have hcases : v = 0 ∨ v = 1 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      all_goals
        dsimp only [c']
        change ∃ r : core.result.Result request.binary.Occurrence request.DecodeError,
          (do
            let r1 ← request.binary.word rest c'
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let (size, word) := val
              let i1 ← tag / (⟨8, by decide⟩ : Std.U64)
              let i2 ← lift (UScalar.cast .U32 i1)
              let i3 ← start + size
              Result.ok (core.result.Result.Ok (mkOcc i2 c' start i3 word))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                request.binary.Occurrence (core.convert.FromSame request.DecodeError) residual) =
            Result.ok r ∧
          (match r with
           | .Ok item =>
               offset.val < item.start.val ∧ offset.val < item.end.val ∧
               item.start.val ≤ item.end.val ∧ item.end.val ≤ endLimit.val ∧
               item.encoding.val < 8
           | .Err _ => True)
        have hcLt : c'.val < 8 := hclt
        obtain ⟨wr, hword, hwordBound⟩ := binary_word_total_bounds rest c'
        rw [hword]
        simp only [bind_ok]
        cases wr with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, bind_ok]
          exact ⟨.Err e, rfl, trivial⟩
        | Ok p2 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          rcases p2 with ⟨size, word⟩
          obtain ⟨hsizePos, hsizeLe⟩ := hwordBound
          have hdiv : tag / (⟨8, by decide⟩ : Std.U64) =
              Result.ok ⟨tag.val / 8,
                Nat.lt_of_le_of_lt (Nat.div_le_self ..) tag.bound⟩ :=
            UScalar.div_of_ne_zero tag _ (by decide)
          rw [hdiv]
          simp only [bind_ok]
          have hsumRoom : start.val + size.val < UScalarTy.Usize.size := by
            have hb := bytes.bound
            rw [hrestLen] at hsizeLe
            rw [hstartVal]; omega
          obtain ⟨endU, hendEq, hendVal⟩ :=
            usize_add_val_ok start size hsumRoom
          rw [hendEq]
          simp only [bind_ok]
          refine ⟨.Ok (mkOcc (UScalar.cast .U32 ⟨tag.val / 8,
              Nat.lt_of_le_of_lt (Nat.div_le_self ..) tag.bound⟩)
            c' start endU word), rfl, ?_⟩
          simp only [mkOcc]
          refine ⟨?_, ?_, ?_, ?_, hcLt⟩
          · rw [hstartVal]; omega
          · rw [hendVal, hstartVal]; omega
          · rw [hendVal]; omega
          · rw [hendVal, hstartVal]
            rw [hrestLen] at hsizeLe
            omega
    -- establish the encoding-valued shape of the tail computation
    change ∃ r : core.result.Result request.binary.Occurrence request.DecodeError,
      ((match enc with
       | ⟨2, _⟩ => do
         let r1 ← wire.length rest
         match r1 with
         | .Ok p1 =>
           let (n, count) := p1
           let start1 ← start + n
           let i1 ← tag / (⟨8, by decide⟩ : Std.U64)
           let i2 ← lift (UScalar.cast .U32 i1)
           let i3 ← start1 + count
           Result.ok (core.result.Result.Ok (mkOcc i2 enc start1 i3 (⟨0, by decide⟩ : Std.U64)))
         | .Err _ => Result.ok (core.result.Result.Err request.DecodeError.Malformed)
       | ⟨3, _⟩ => do
         let i1 ← tag / (⟨8, by decide⟩ : Std.U64)
         let i2 ← lift (UScalar.cast .U32 i1)
         let i3 ← start + (⟨0, by decide⟩ : Std.Usize)
         Result.ok (core.result.Result.Ok (mkOcc i2 enc start i3 (⟨0, by decide⟩ : Std.U64)))
       | ⟨4, _⟩ => do
         let i1 ← tag / (⟨8, by decide⟩ : Std.U64)
         let i2 ← lift (UScalar.cast .U32 i1)
         let i3 ← start + (⟨0, by decide⟩ : Std.Usize)
         Result.ok (core.result.Result.Ok (mkOcc i2 enc start i3 (⟨0, by decide⟩ : Std.U64)))
       | _ => do
         let r1 ← request.binary.word rest enc
         let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
         match cf with
         | core.ops.control_flow.ControlFlow.Continue val =>
           let (size, word) := val
           let i1 ← tag / (⟨8, by decide⟩ : Std.U64)
           let i2 ← lift (UScalar.cast .U32 i1)
           let i3 ← start + size
           Result.ok (core.result.Result.Ok (mkOcc i2 enc start i3 word))
         | core.ops.control_flow.ControlFlow.Break residual =>
           core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
             request.binary.Occurrence (core.convert.FromSame request.DecodeError) residual)
       : Result (core.result.Result request.binary.Occurrence request.DecodeError))
      = Result.ok r ∧
      (match r with
       | .Ok item =>
           offset.val < item.start.val ∧ offset.val < item.end.val ∧
           item.start.val ≤ item.end.val ∧ item.end.val ≤ endLimit.val ∧
           item.encoding.val < 8
       | .Err _ => True)
    have hencVal : enc.val = tag.val % 8 := by
      apply UScalar.cast_val_of_lt
      change tag.val % 8 < 256
      have := Nat.mod_le tag.val 8
      have := Nat.mod_lt tag.val (show 0 < 8 by decide)
      omega
    have hencLt : enc.val < 8 := by rw [hencVal]; exact Nat.mod_lt _ (by decide)
    by_cases he2 : enc.val = 2
    · have heEq : enc = (⟨2, by decide⟩ : Std.U8) := UScalar.val_inj he2
      rw [heEq]
      have hLt : (⟨2, by decide⟩ : Std.U8).val < 8 := by decide
      obtain ⟨lr, hlenCall⟩ := wire_length_total_complete rest
      rw [hlenCall]
      cases lr with
      | Err e => exact ⟨.Err .Malformed, rfl, trivial⟩
      | Ok p1 =>
        simp only [bind_ok]
        rcases p1 with ⟨n, count⟩
        obtain ⟨hnLe, hroomSum⟩ := wire_length_ok_props rest hlenCall
        have hstartNRoom : start.val + n.val < UScalarTy.Usize.size := by
          have hb := bytes.bound
          rw [hstartVal]; omega
        obtain ⟨start1, hstart1Eq, hstart1Val⟩ := usize_add_val_ok start n hstartNRoom
        rw [hstart1Eq]
        simp only [bind_ok]
        have hsumRoom : start1.val + count.val < UScalarTy.Usize.size := by
          have hb := bytes.bound
          rw [hstart1Val, hstartVal]
          rw [hrestLen] at hroomSum
          omega
        obtain ⟨endU, hendEq, hendVal⟩ := usize_add_val_ok start1 count hsumRoom
        have hdiv : tag / (⟨8, by decide⟩ : Std.U64) =
            Result.ok ⟨tag.val / 8,
              Nat.lt_of_le_of_lt (Nat.div_le_self ..) tag.bound⟩ :=
          UScalar.div_of_ne_zero tag _ (by decide)
        rw [hdiv, hendEq]
        simp only [bind_ok]
        refine ⟨.Ok (mkOcc (UScalar.cast .U32 ⟨tag.val / 8,
            Nat.lt_of_le_of_lt (Nat.div_le_self ..) tag.bound⟩)
          (⟨2, by decide⟩ : Std.U8) start1 endU
          (⟨0, by decide⟩ : Std.U64)), rfl, ?_⟩
        simp only [mkOcc]
        refine ⟨?_, ?_, ?_, ?_, hLt⟩
        · rw [hstart1Val, hstartVal]; omega
        · rw [hendVal, hstart1Val, hstartVal]; omega
        · rw [hendVal]; omega
        · rw [hendVal, hstart1Val, hstartVal]
          rw [hrestLen] at hroomSum
          omega
    · by_cases he3 : enc.val = 3
      · have heEq : enc = (⟨3, by decide⟩ : Std.U8) := UScalar.val_inj he3
        rw [heEq]
        have hLt : (⟨3, by decide⟩ : Std.U8).val < 8 := by decide
        have hdiv : tag / (⟨8, by decide⟩ : Std.U64) =
            Result.ok ⟨tag.val / 8,
              Nat.lt_of_le_of_lt (Nat.div_le_self ..) tag.bound⟩ :=
          UScalar.div_of_ne_zero tag _ (by decide)
        rw [hdiv]
        simp only [bind_ok]
        rw [show start + (⟨0, by decide⟩ : Std.Usize) = Result.ok start from
          UScalar.add_eq_ok_iff.mpr rfl]
        simp only [bind_ok]
        refine ⟨.Ok (mkOcc (UScalar.cast .U32 ⟨tag.val / 8,
            Nat.lt_of_le_of_lt (Nat.div_le_self ..) tag.bound⟩)
          (⟨3, by decide⟩ : Std.U8) start start
          (⟨0, by decide⟩ : Std.U64)), rfl, ?_⟩
        simp only [mkOcc]
        refine ⟨?_, ?_, Nat.le_refl _, hstartLeEnd, hLt⟩
        · rw [hstartVal]; omega
        · rw [hstartVal]; omega
      · by_cases he4 : enc.val = 4
        · have heEq : enc = (⟨4, by decide⟩ : Std.U8) := UScalar.val_inj he4
          rw [heEq]
          have hLt : (⟨4, by decide⟩ : Std.U8).val < 8 := by decide
          have hdiv : tag / (⟨8, by decide⟩ : Std.U64) =
              Result.ok ⟨tag.val / 8,
                Nat.lt_of_le_of_lt (Nat.div_le_self ..) tag.bound⟩ :=
            UScalar.div_of_ne_zero tag _ (by decide)
          rw [hdiv]
          simp only [bind_ok]
          rw [show start + (⟨0, by decide⟩ : Std.Usize) = Result.ok start from
            UScalar.add_eq_ok_iff.mpr rfl]
          simp only [bind_ok]
          refine ⟨.Ok (mkOcc (UScalar.cast .U32 ⟨tag.val / 8,
              Nat.lt_of_le_of_lt (Nat.div_le_self ..) tag.bound⟩)
            (⟨4, by decide⟩ : Std.U8) start start
            (⟨0, by decide⟩ : Std.U64)), rfl, ?_⟩
          simp only [mkOcc]
          refine ⟨?_, ?_, Nat.le_refl _, hstartLeEnd, hLt⟩
          · rw [hstartVal]; omega
          · rw [hstartVal]; omega
        · -- default encoding arm
          rcases enc with ⟨v, hv⟩
          let c' : Std.U8 := { val := v, bound := hv }
          have hc2 : c'.val ≠ 2 := by simpa [c'] using he2
          have hc3 : c'.val ≠ 3 := by simpa [c'] using he3
          have hc4 : c'.val ≠ 4 := by simpa [c'] using he4
          have hclt : c'.val < 8 := by simpa [c'] using hencLt
          have hvLt : v < 8 := hclt
          have hv2 : v ≠ 2 := hc2
          have hv3 : v ≠ 3 := hc3
          have hv4 : v ≠ 4 := hc4
          have hcases : v = 0 ∨ v = 1 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl
          all_goals
            dsimp only [c']
            change ∃ r : core.result.Result request.binary.Occurrence request.DecodeError,
              (do
                let r1 ← request.binary.word rest c'
                let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
                match cf with
                | core.ops.control_flow.ControlFlow.Continue val =>
                  let (size, word) := val
                  let i1 ← tag / (⟨8, by decide⟩ : Std.U64)
                  let i2 ← lift (UScalar.cast .U32 i1)
                  let i3 ← start + size
                  Result.ok (core.result.Result.Ok (mkOcc i2 c' start i3 word))
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    request.binary.Occurrence (core.convert.FromSame request.DecodeError) residual) =
                Result.ok r ∧
              (match r with
               | .Ok item =>
                   offset.val < item.start.val ∧ offset.val < item.end.val ∧
                   item.start.val ≤ item.end.val ∧ item.end.val ≤ endLimit.val ∧
                   item.encoding.val < 8
               | .Err _ => True)
            exact hdefault c' hc2 hc3 hc4 hclt


def FrameListProps (schema : descriptor.schema.Schema) (bytesLen rowsLen : Nat)
    (frames : alloc.vec.Vec request.binary.Frame) : Prop :=
  ∀ f ∈ frames.val,
    f.end.val ≤ bytesLen ∧
    f.row.val < rowsLen ∧
    (∀ idx, f.message = some idx → idx.val < schema.messages.val.length)

def FrameOffsetBound (offset : Std.Usize) (frames : alloc.vec.Vec request.binary.Frame) : Prop :=
  ∀ f ∈ frames.val, offset.val ≤ f.end.val

def FrameOrdered (frames : alloc.vec.Vec request.binary.Frame) : Prop :=
  frames.val.Pairwise (fun a b : request.binary.Frame => b.end.val ≤ a.end.val)

def BinInv (schema : descriptor.schema.Schema) (bytesLen : Nat)
    (d : request.binary.Decoder) (offset : Std.Usize) : Prop :=
  offset.val ≤ bytesLen ∧
  1 ≤ d.rows.val.length ∧
  decoderWeight d ≤ 2 + 16 * offset.val ∧
  (∀ r ∈ d.rows.val, RowChildren d.rows.val.length r) ∧
  FrameListProps schema bytesLen d.rows.val.length d.frames ∧
  FrameOrdered d.frames ∧
  FrameOffsetBound offset d.frames

private theorem frames_last_decomp (d : request.binary.Decoder)
    (parent : request.binary.Frame)
    (hne : d.frames.val ≠ [])
    (hlast : d.frames.val[d.frames.val.length - 1]'(by
      have hp : 0 < d.frames.val.length := List.length_pos_iff.mpr hne
      omega) = parent) :
    d.frames.val = d.frames.val.dropLast ++ [parent] := by
  have hget : d.frames.val.getLast? = some parent := by
    rw [List.getLast?_eq_some_getLast hne]
    have hlastEq : d.frames.val.getLast hne = parent := by
      rw [List.getLast_eq_getElem hne]
      exact hlast
    rw [hlastEq]
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hget
  have hdrop : d.frames.val.dropLast = ys := by rw [hys, List.dropLast_concat]
  rw [hdrop]
  exact hys

theorem binary_decoder_skip_total_inv
    (schema : descriptor.schema.Schema) (bytesLen : Nat)
    (d : request.binary.Decoder) (parent : request.binary.Frame)
    (item : request.binary.Occurrence) (offset : Std.Usize)
    (inv : BinInv schema bytesLen d offset)
    (hne : d.frames.val ≠ [])
    (hlast : d.frames.val[d.frames.val.length - 1]'(by
      have hp : 0 < d.frames.val.length := List.length_pos_iff.mpr hne
      omega) = parent)
    (hipos : offset.val < item.end.val)
    (hiend : item.end.val ≤ parent.end.val)
    (hweight : decoderWeight d + 2 < UScalarTy.Usize.size) :
    ∃ out : request.binary.Decoder,
      request.binary.Decoder.skip d parent item = .ok (item.end, out) ∧
      BinInv schema bytesLen out item.end ∧
      decoderWeight out ≤ decoderWeight d + 2 ∧
      out.frames.val.length ≤ d.frames.val.length + 1 ∧
      d.rows.val.length ≤ out.rows.val.length := by
  classical
  unfold request.binary.Decoder.skip
  have hdecomp := frames_last_decomp d parent hne hlast
  have hparentMem : parent ∈ d.frames.val := by
    rw [hdecomp]; simp
  have hparentProps := inv.2.2.2.2.1 parent hparentMem
  have hrowLt : parent.row.val < d.rows.val.length := hparentProps.2.1
  have hloan := vec_index_mut_of_lt_bin d.rows parent.row hrowLt
  rw [hloan]
  simp only [bind_ok]
  let oldRow : request.Row := d.rows.val[parent.row.val]'hrowLt
  have hchildOld : RowChildren d.rows.val.length oldRow :=
    inv.2.2.2.1 oldRow (List.getElem_mem hrowLt)
  have hrowNewChild : RowChildren d.rows.val.length { oldRow with unknown := true } := by
    intro f hf v hv
    exact hchildOld f hf v hv
  let rowsNew := d.rows.set parent.row { oldRow with unknown := true }
  have hrowsNewLen : rowsNew.val.length = d.rows.val.length := by
    simp [rowsNew, Slice.set, List.length_set]
  have hrowsNewChildren : ∀ r ∈ rowsNew.val, RowChildren rowsNew.val.length r := by
    have hsets := rows_children_set_row_bin d.rows parent.row { oldRow with unknown := true }
      inv.2.2.2.1 hrowNewChild
    have hlenEq : rowsNew.val.length = (d.rows.set parent.row { oldRow with unknown := true }).val.length := rfl
    intro r hr
    rw [hlenEq]
    exact hsets r (by simpa [rowsNew, Slice.set] using hr)
  have hrowsNewW : rowsWeight rowsNew ≤ rowsWeight d.rows + 1 := by
    have hset := rowsWeight_set_le_add_bin d.rows parent.row { oldRow with unknown := true }
      hrowLt (by change rowWeight oldRow ≤ rowWeight oldRow + 1; omega)
    simpa [rowsNew, Slice.set] using hset
  by_cases henc : item.encoding = (⟨3, by decide⟩ : Std.U8)
  · rw [ite_eq_left henc]
    have hroomFrames : d.frames.val.length + 1 < UScalarTy.Usize.size := by
      have hle : d.frames.val.length ≤ decoderWeight d := by
        unfold decoderWeight; omega
      omega
    let newFrame : request.binary.Frame :=
      { parent with message := none, delimiter := item.number }
    let framesNew : alloc.vec.Vec request.binary.Frame :=
      ⟨d.frames.val ++ [newFrame], by simpa [List.length_append] using hroomFrames⟩
    have hpushFrames : alloc.vec.Vec.push d.frames newFrame = Result.ok framesNew :=
      alloc.vec.Vec.push_of_lt d.frames newFrame hroomFrames
    rw [hpushFrames]
    simp only [bind_ok]
    refine ⟨{ d with rows := rowsNew, frames := framesNew }, rfl, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- offset ≤ bytesLen
        have hpEnd := hparentProps.1
        omega
      · -- rows nonempty
        rw [hrowsNewLen]
        exact inv.2.1
      · -- weight bound
        have hframeLen : framesNew.val.length = d.frames.val.length + 1 := by
          simp [framesNew]
        have hdecOut : decoderWeight { d with rows := rowsNew, frames := framesNew } =
            rowsWeight rowsNew + framesNew.val.length := rfl
        rw [hdecOut, hframeLen]
        have hrowDec : rowsWeight rowsNew + d.frames.val.length ≤
            rowsWeight d.rows + d.frames.val.length + 1 := by omega
        have hwOld := inv.2.2.1
        unfold decoderWeight at hwOld
        omega
      · -- rows children
        exact hrowsNewChildren
      · -- frame props
        intro f hf
        rcases List.mem_append.mp hf with hold | hnew
        · obtain ⟨h1, h2, h3⟩ := inv.2.2.2.2.1 f hold
          refine ⟨h1, ?_, h3⟩
          rw [hrowsNewLen]
          exact h2
        · simp only [List.mem_singleton] at hnew
          subst hnew
          refine ⟨?_, ?_, ?_⟩
          · exact hparentProps.1
          · change parent.row.val < rowsNew.val.length
            rw [hrowsNewLen]
            exact hparentProps.2.1
          · intro idx hidx; simp [newFrame] at hidx
      · -- frame ordered
        apply frame_order_push_bin inv.2.2.2.2.2.1
        intro y hy
        have hyEq : y = parent := by
          have hlastSome : d.frames.val.getLast? = some parent := by
            rw [List.getLast?_eq_some_getLast hne]
            congr 1
            rw [List.getLast_eq_getElem hne]
            exact hlast
          rw [hlastSome] at hy
          exact (Option.some.inj hy).symm
        rw [hyEq]
        simp [newFrame]
      · -- offset bound all frames
        intro f hf
        rcases List.mem_append.mp hf with hold | hnew
        · have hpair := frame_order_decomp_bin (ys := d.frames.val.dropLast) (f := parent)
            (hdecomp ▸ inv.2.2.2.2.2.1)
          have hmem : f ∈ d.frames.val.dropLast ∨ f = parent := by
            have := hdecomp ▸ hold
            simpa using this
          rcases hmem with hdrop | rfl
          · have := hpair.2 f hdrop; omega
          · exact hiend
        · simp only [List.mem_singleton] at hnew
          subst hnew
          show item.end.val ≤ parent.end.val
          exact hiend
    · -- weight increase
      have hframeLen : framesNew.val.length = d.frames.val.length + 1 := by
        simp [framesNew]
      have hdecOut : decoderWeight { d with rows := rowsNew, frames := framesNew } =
          rowsWeight rowsNew + framesNew.val.length := rfl
      rw [hdecOut, hframeLen]
      unfold decoderWeight
      omega
    · -- frame count growth
      show framesNew.val.length ≤ d.frames.val.length + 1
      rw [show framesNew.val.length = d.frames.val.length + 1 from by simp [framesNew]]
      omega
    · -- row count monotonic
      show d.rows.val.length ≤ rowsNew.val.length
      rw [hrowsNewLen]
      omega
  · rw [ite_eq_right henc]
    refine ⟨{ d with rows := rowsNew }, rfl, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [hrowsNewLen]
        exact inv.2.1
      · have hdecOut : decoderWeight { d with rows := rowsNew } =
            rowsWeight rowsNew + d.frames.val.length := rfl
        rw [hdecOut]
        have hwOld := inv.2.2.1
        unfold decoderWeight at hwOld
        omega
      · exact hrowsNewChildren
      · intro f hf
        obtain ⟨h1, h2, h3⟩ := inv.2.2.2.2.1 f hf
        refine ⟨h1, ?_, h3⟩
        rw [hrowsNewLen]
        exact h2
      · exact inv.2.2.2.2.2.1
      · -- offset bound with new offset item.end
        intro f hf
        have hpair := frame_order_decomp_bin (ys := d.frames.val.dropLast) (f := parent)
          (hdecomp ▸ inv.2.2.2.2.2.1)
        have hmem : f ∈ d.frames.val.dropLast ∨ f = parent := by
          have := hdecomp ▸ hf
          simpa using this
        rcases hmem with hdrop | rfl
        · have := hpair.2 f hdrop; omega
        · exact hiend
    · -- weight increase
      have hdecOut : decoderWeight { d with rows := rowsNew } =
          rowsWeight rowsNew + d.frames.val.length := rfl
      rw [hdecOut]
      unfold decoderWeight
      omega
    · -- frame count growth
      show d.frames.val.length ≤ d.frames.val.length + 1
      omega
    · -- row count monotonic
      show d.rows.val.length ≤ rowsNew.val.length
      rw [hrowsNewLen]
      omega


-- ---------------------------------------------------------------------------
-- Schema lookup bounds and column child types

private theorem binary_message_id_loop_total_bounds
    (schema : descriptor.schema.Schema) (name1 : name.Text) :
    ∀ i : Std.Usize, i.val ≤ schema.messages.val.length →
      Total (request.binary.message_id_loop schema name1 i) := by
  apply loop_total_index
    (fun i => request.binary.message_id_loop.body schema name1 i)
    (fun i => i) schema.messages.len
  · intro x; simp [LoopBound.steps]
  · simpa [usize_size] using schema.messages.bound
  · intro x hx
    unfold request.binary.message_id_loop.body
    dsimp only
    by_cases hlt : x < schema.messages.len
    case pos =>
      rw [ite_eq_left hlt]
      have hltv : x.val < schema.messages.val.length := hlt
      have hidx : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice descriptor.schema.Message)
          schema.messages x = .ok (schema.messages.val[x.val]'hltv) := by
        simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
          (Slice.index_usize_of_lt schema.messages.deref x hltv)
      rw [hidx]
      simp only [bind_ok]
      rw [textEquality (schema.messages.val[x.val]'hltv).name name1]
      simp only [bind_ok]
      by_cases hb : (schema.messages.val[x.val]'hltv).name = name1
      · rw [decide_eq_true hb]; simp
      · rw [decide_eq_false hb]; simp only [Bool.false_eq_true, ite_false]
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hlen := schema.messages.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hroom]
        exact ⟨_, rfl⟩
    case neg =>
      rw [ite_eq_right hlt]
      exact ⟨_, rfl⟩
  · intro x y hx hbodyEq
    by_cases hlt : x < schema.messages.len
    case neg =>
      unfold request.binary.message_id_loop.body at hbodyEq
      dsimp only at hbodyEq
      rw [ite_eq_right hlt] at hbodyEq
      simp at hbodyEq
    case pos =>
      unfold request.binary.message_id_loop.body at hbodyEq
      dsimp only at hbodyEq
      rw [ite_eq_left hlt] at hbodyEq
      have hltv : x.val < schema.messages.val.length := hlt
      have hidx : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice descriptor.schema.Message)
          schema.messages x = .ok (schema.messages.val[x.val]'hltv) := by
        simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
          (Slice.index_usize_of_lt schema.messages.deref x hltv)
      rw [hidx] at hbodyEq
      simp only [bind_ok] at hbodyEq
      rw [textEquality (schema.messages.val[x.val]'hltv).name name1] at hbodyEq
      simp only [bind_ok] at hbodyEq
      by_cases hb : (schema.messages.val[x.val]'hltv).name = name1
      · rw [decide_eq_true hb] at hbodyEq
        simp at hbodyEq
      · rw [decide_eq_false hb] at hbodyEq
        simp only [Bool.false_eq_true, ite_false] at hbodyEq
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hlen := schema.messages.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hroom] at hbodyEq
        simp only [bind_ok] at hbodyEq
        injection hbodyEq with hcontEq
        injection hcontEq with hy
        refine ⟨?_, ?_, hlt⟩
        · rw [← hy]
          change x.val + 1 ≤ schema.messages.val.length
          omega
        · rw [← hy]
  · intro x hx; exact hx

theorem binary_message_id_total_bounds
    (schema : descriptor.schema.Schema) (name1 : name.Text) :
    ∃ r : core.result.Result Std.Usize request.DecodeError,
      request.binary.message_id schema name1 = .ok r ∧
      (match r with
       | .Ok i => i.val < schema.messages.val.length
       | .Err _ => True) := by
  classical
  -- prove the strengthened loop result by postcondition induction
  let body : Std.Usize → Result (ControlFlow Std.Usize
      (core.result.Result Std.Usize request.DecodeError)) :=
    fun i => request.binary.message_id_loop.body schema name1 i
  let Inv : Std.Usize → Prop := fun i => i.val ≤ schema.messages.val.length
  let rank : Std.Usize → Nat := fun i => schema.messages.val.length - i.val
  let Post : core.result.Result Std.Usize request.DecodeError → Prop := fun r =>
    match r with
    | .Ok i => i.val < schema.messages.val.length
    | .Err _ => True
  have hInv : ∀ x, Inv x → ∀ y, body x = .ok (.cont y) → Inv y := by
    intro x hx y hc
    unfold body request.binary.message_id_loop.body at hc
    dsimp only at hc
    by_cases hlt : x < schema.messages.len
    case neg =>
      rw [ite_eq_right hlt] at hc; simp at hc
    case pos =>
      rw [ite_eq_left hlt] at hc
      have hltv : x.val < schema.messages.val.length := hlt
      have hidx : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice descriptor.schema.Message)
          schema.messages x = .ok (schema.messages.val[x.val]'hltv) := by
        simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
          (Slice.index_usize_of_lt schema.messages.deref x hltv)
      rw [hidx] at hc
      simp only [bind_ok] at hc
      rw [textEquality (schema.messages.val[x.val]'hltv).name name1] at hc
      simp only [bind_ok] at hc
      by_cases hb : (schema.messages.val[x.val]'hltv).name = name1
      · rw [decide_eq_true hb] at hc; simp at hc
      · rw [decide_eq_false hb] at hc
        simp only [Bool.false_eq_true, ite_false] at hc
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hlen := schema.messages.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hroom] at hc
        simp only [bind_ok] at hc
        injection hc with hcontEq
        injection hcontEq with hy
        rw [← hy]
        change x.val + 1 ≤ schema.messages.val.length
        omega
  have hbody : ∀ x, Inv x → ∃ flow, body x = .ok flow := by
    intro x hx
    unfold body request.binary.message_id_loop.body
    dsimp only
    by_cases hlt : x < schema.messages.len
    case pos =>
      rw [ite_eq_left hlt]
      have hltv : x.val < schema.messages.val.length := hlt
      have hidx : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice descriptor.schema.Message)
          schema.messages x = .ok (schema.messages.val[x.val]'hltv) := by
        simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
          (Slice.index_usize_of_lt schema.messages.deref x hltv)
      rw [hidx]
      simp only [bind_ok]
      rw [textEquality (schema.messages.val[x.val]'hltv).name name1]
      simp only [bind_ok]
      by_cases hb : (schema.messages.val[x.val]'hltv).name = name1
      · rw [decide_eq_true hb]; exact ⟨_, rfl⟩
      · rw [decide_eq_false hb]; simp only [Bool.false_eq_true, ite_false]
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hlen := schema.messages.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hroom]
        exact ⟨_, rfl⟩
    case neg =>
      rw [ite_eq_right hlt]
      exact ⟨_, rfl⟩
  have hfit : ∀ x, Inv x → rank x + 1 ≤ LoopBound.steps x := by
    intro x hx
    simp only [LoopBound.steps]
    have hb := x.bound
    have hlen := schema.messages.bound
    rw [usize_size] at hb hlen ⊢
    dsimp only [rank]
    omega
  have hrank : ∀ x y, Inv x → body x = .ok (.cont y) → rank y < rank x := by
    intro x y hx hc
    have hy := hInv x hx y hc
    unfold body request.binary.message_id_loop.body at hc
    dsimp only at hc
    by_cases hlt : x < schema.messages.len
    case neg =>
      rw [ite_eq_right hlt] at hc; simp at hc
    case pos =>
      rw [ite_eq_left hlt] at hc
      have hltv : x.val < schema.messages.val.length := hlt
      have hidx : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice descriptor.schema.Message)
          schema.messages x = .ok (schema.messages.val[x.val]'hltv) := by
        simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
          (Slice.index_usize_of_lt schema.messages.deref x hltv)
      rw [hidx] at hc
      simp only [bind_ok] at hc
      rw [textEquality (schema.messages.val[x.val]'hltv).name name1] at hc
      simp only [bind_ok] at hc
      by_cases hb : (schema.messages.val[x.val]'hltv).name = name1
      · rw [decide_eq_true hb] at hc; simp at hc
      · rw [decide_eq_false hb] at hc
        simp only [Bool.false_eq_true, ite_false] at hc
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hlen := schema.messages.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hroom] at hc
        simp only [bind_ok] at hc
        injection hc with hcontEq
        injection hcontEq with hyEq
        dsimp only [rank]
        rw [← hyEq]
        change schema.messages.val.length - (x.val + 1) < schema.messages.val.length - x.val
        omega
  have hdone : ∀ x y, Inv x → body x = .ok (.done y) → Post y := by
    intro x y hx hd
    unfold body request.binary.message_id_loop.body at hd
    dsimp only at hd
    by_cases hlt : x < schema.messages.len
    case neg =>
      rw [ite_eq_right hlt] at hd; simp at hd
      subst y
      exact trivial
    case pos =>
      rw [ite_eq_left hlt] at hd
      have hltv : x.val < schema.messages.val.length := hlt
      have hidx : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice descriptor.schema.Message)
          schema.messages x = .ok (schema.messages.val[x.val]'hltv) := by
        simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
          (Slice.index_usize_of_lt schema.messages.deref x hltv)
      rw [hidx] at hd
      simp only [bind_ok] at hd
      rw [textEquality (schema.messages.val[x.val]'hltv).name name1] at hd
      simp only [bind_ok] at hd
      by_cases hb : (schema.messages.val[x.val]'hltv).name = name1
      · rw [decide_eq_true hb] at hd
        simp only [ite_true] at hd
        simp only [Result.ok.injEq, ControlFlow.done.injEq] at hd
        rw [← hd]
        exact hltv
      · rw [decide_eq_false hb] at hd
        simp only [Bool.false_eq_true, ite_false] at hd
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hlen := schema.messages.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hroom] at hd
        simp at hd
  have hloop := loop_total_of_invariant_post body Inv rank Post
    hInv hfit hbody hrank hdone
  obtain ⟨res, hres, hpost⟩ := hloop (⟨0, by decide⟩ : Std.Usize) (Nat.zero_le _)
  refine ⟨res, ?_, hpost⟩
  unfold request.binary.message_id request.binary.message_id_loop
  exact hres

theorem binary_child_type_total_spec
    (field : descriptor.schema.Column) (schema : descriptor.schema.Schema)
    (map_entry : Bool) :
    ∃ r : core.result.Result (Std.Usize × Bool) request.DecodeError,
      request.binary.Column.child_type field schema map_entry = .ok r ∧
      (match r with
       | .Ok p => p.1.val < schema.messages.val.length
       | .Err _ => True) := by
  classical
  unfold request.binary.Column.child_type
  cases htype : field.type_name with
  | none => exact ⟨.Err .UnknownType, rfl, trivial⟩
  | some name1 =>
    dsimp only
    obtain ⟨mid, hmid, hmidSpec⟩ := binary_message_id_total_bounds schema name1
    rw [hmid]
    simp only [bind_ok]
    cases mid with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]
      exact ⟨core.result.Result.Err e, rfl, trivial⟩
    | Ok id =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      by_cases hdel : field.delimited = true
      · rw [ite_eq_left hdel]
        by_cases hmap : map_entry = true
        · rw [ite_eq_left hmap]
          exact ⟨.Ok (id, false), rfl, hmidSpec⟩
        · rw [ite_eq_right hmap]
          have hvlt : id.val < schema.messages.val.length := hmidSpec
          have hidx := AuthzProof.RequestInnerLaws.vec_index_of_lt schema.messages id hvlt
          rw [hidx]
          simp only [bind_ok]
          exact ⟨.Ok (id, Bool.not (schema.messages.val[id.val]'hvlt).map_entry), rfl, hmidSpec⟩
      · rw [ite_eq_right hdel]
        exact ⟨.Ok (id, false), rfl, hmidSpec⟩



-- ---------------------------------------------------------------------------
-- Decoder child transitions

private theorem vec_set_length_bin {α : Type} (v : alloc.vec.Vec α)
    (i : Std.Usize) (x : α) :
    (v.set i x).val.length = v.val.length := by
  simp [Slice.set, List.length_set]

private theorem vec_set_get_eq_bin {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (x : α) (h : i.val < v.val.length) :
    (v.set i x).val[i.val]'(by rw [vec_set_length_bin]; exact h) = x := by
  simp only [Slice.set]
  exact List.getElem_set_self (by simp [h])

private theorem child_fresh_decoder
    (self : request.binary.Decoder)
    (rows : alloc.vec.Vec request.Row) (row : Std.Usize)
    (field : descriptor.schema.Column) (i : Std.Usize)
    (hrow : row.val < rows.val.length)
    (hi : i.val < (rows.val[row.val]'hrow).fields.val.length)
    (hchildren : ∀ r ∈ rows.val, RowChildren rows.val.length r)
    (hcap : rowsWeight rows + 2 < UScalarTy.Usize.size) :
    ∃ out : request.binary.Decoder,
      ((do
        let next := alloc.vec.Vec.len rows
        let r3 ← request.binary.Row.empty
        let v ← alloc.vec.Vec.push rows r3
        let (r4, index_mut_back) ← alloc.vec.Vec.index_mut
          (core.slice.index.SliceIndexUsizeSlice request.Row) v row
        let r5 ← request.binary.Row.put r4 i field
          (request.Value.Message next)
        let v3 := index_mut_back r5
        Result.ok (core.result.Result.Ok next, { self with rows := v3 })) :
          Result ((core.result.Result Std.Usize request.DecodeError) ×
            request.binary.Decoder)) =
        Result.ok (core.result.Result.Ok (alloc.vec.Vec.len rows), out) ∧
      decoderWeight out ≤ rowsWeight rows + 2 + self.frames.val.length ∧
      out.frames = self.frames ∧
      (∀ r ∈ out.rows.val, RowChildren out.rows.val.length r) ∧
      (alloc.vec.Vec.len rows).val < out.rows.val.length ∧
      out.rows.val.length = rows.val.length + 1 ∧
      rows.val.length ≤ out.rows.val.length := by
  classical
  let next : Std.Usize := alloc.vec.Vec.len rows
  have hnextVal : next.val = rows.val.length := by
    simp [next, alloc.vec.Vec.len_val]
  have hrowsLenW : rows.val.length ≤ rowsWeight rows := by
    unfold rowsWeight; omega
  have hroomPush : rows.val.length + 1 < UScalarTy.Usize.size := by omega
  obtain ⟨r3, hEmpty, hfields3, hunknown3, hw3⟩ := binary_row_empty_spec
  let v : alloc.vec.Vec request.Row :=
    ⟨rows.val ++ [r3], by simpa [List.length_append] using hroomPush⟩
  have hpush : alloc.vec.Vec.push rows r3 = Result.ok v := by
    exact alloc.vec.Vec.push_of_lt rows r3 hroomPush
  have hvval : v.val = rows.val ++ [r3] := rfl
  have hvlen : v.val.length = rows.val.length + 1 := by
    rw [hvval]; simp
  have hd : row.val < v.val.length := by rw [hvlen]; omega
  let r4 : request.Row := v.val[row.val]'hd
  have hloan := vec_index_mut_of_lt_bin v row hd
  have hgetV : r4 = rows.val[row.val]'hrow := by
    dsimp only [r4, v]
    exact List.getElem_append_left (bs := [r3]) hrow
  have hi4 : i.val < r4.fields.val.length := by
    rw [hgetV]; exact hi
  have hchildrenV : ∀ r ∈ v.val, RowChildren v.val.length r := by
    intro r hr
    rw [hvval] at hr
    rcases List.mem_append.mp hr with hold | hnew
    · exact row_children_mono_bin (by omega) (hchildren r hold)
    · rcases List.mem_cons.mp hnew with rfl | hnil
      · intro f hf
        simp only [hfields3] at hf
        simp at hf
      · simp at hnil
  have hchildR4 : RowChildren v.val.length r4 :=
    hchildrenV r4 (List.getElem_mem hd)
  have hrowW : rowWeight r4 ≤ rowsWeight rows := by
    rw [hgetV]
    exact rowWeight_le_rowsWeight_bin (List.getElem_mem hrow)
  have hweightPut : rowWeight r4 + 1 < UScalarTy.Usize.size := by omega
  have hvalChild : ValueChildBound v.val.length (request.Value.Message next) := by
    simp only [ValueChildBound]
    rw [hnextVal, hvlen]
    omega
  obtain ⟨r5, hput, hlen5, hw5, hchild5⟩ :=
    binary_row_put_total_weight v.val.length r4 i field
      (request.Value.Message next) hi4 hweightPut hchildR4 hvalChild
  have hsetLen : (v.set row r5).val.length = rows.val.length + 1 := by
    rw [vec_set_length_bin, hvlen]
  have hwV : rowsWeight v ≤ rowsWeight rows + 1 :=
    rowsWeight_push_le_add_bin rows r3 v hpush hw3
  have hwSet : rowsWeight (v.set row r5) ≤ rowsWeight v + 1 := by
    exact rowsWeight_set_le_add_bin v row r5 hd hw5
  have hchildSet : ∀ r ∈ (v.set row r5).val,
      RowChildren (v.set row r5).val.length r :=
    rows_children_set_row_bin v row r5 hchildrenV hchild5
  let out : request.binary.Decoder := { self with rows := v.set row r5 }
  refine ⟨out, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · -- equality of the generated computation
    dsimp only [out]
    rw [hEmpty]
    simp only [bind_ok]
    rw [hpush]
    simp only [bind_ok]
    rw [hloan]
    simp only [bind_ok]
    rw [hput]
    simp only [bind_ok]
  · dsimp only [out, decoderWeight]
    omega
  · exact hchildSet
  · rw [hsetLen, hnextVal]
    omega
  · rw [hsetLen]
  · rw [hsetLen]; omega


theorem binary_decoder_child_total_weight
    (self : request.binary.Decoder) (row : Std.Usize)
    (field : descriptor.schema.Column) (limit : Std.Usize)
    (hrow : row.val < self.rows.val.length)
    (hchildren : ∀ r ∈ self.rows.val, RowChildren self.rows.val.length r)
    (hweight : decoderWeight self + 4 < UScalarTy.Usize.size) :
    ∃ inner : core.result.Result Std.Usize request.DecodeError,
      ∃ out : request.binary.Decoder,
        request.binary.Decoder.child self row field limit = .ok (inner, out) ∧
        decoderWeight out ≤ decoderWeight self + 4 ∧
        (∀ r ∈ out.rows.val, RowChildren out.rows.val.length r) ∧
        self.rows.val.length ≤ out.rows.val.length ∧
        out.frames = self.frames ∧
        (match inner with
         | .Ok foundIdx => foundIdx.val < out.rows.val.length
         | .Err _ => True) := by
  classical
  unfold request.binary.Decoder.child
  let oldRow : request.Row := self.rows.val[row.val]'hrow
  have hloanRoot : alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice request.Row) self.rows row =
      Result.ok (oldRow, self.rows.set row) :=
    vec_index_mut_of_lt_bin self.rows row hrow
  rw [hloanRoot]
  simp only [bind_ok]
  have holdLen : oldRow.fields.val.length + 1 < UScalarTy.Usize.size := by
    have hfw : oldRow.fields.val.length ≤ rowWeight oldRow := by unfold rowWeight; omega
    have hrw : rowWeight oldRow ≤ rowsWeight self.rows :=
      rowWeight_le_rowsWeight_bin (List.getElem_mem hrow)
    have hdec : rowsWeight self.rows ≤ decoderWeight self := rowsWeight_le_decoderWeight_bin self
    omega
  have hchildOld : RowChildren self.rows.val.length oldRow :=
    hchildren oldRow (List.getElem_mem hrow)
  obtain ⟨idx, r1, hslot, hidx1, hunk1, hlen1, hw1, hchild1⟩ :=
    binary_row_slot_total_weight self.rows.val.length oldRow field
      hchildOld holdLen
  rw [hslot]
  simp only [bind_ok]
  let rowsSlot : alloc.vec.Vec request.Row := self.rows.set row r1
  have hlenSlot : rowsSlot.val.length = self.rows.val.length :=
    vec_set_length_bin self.rows row r1
  have hrowSlot : row.val < rowsSlot.val.length := by
    rw [hlenSlot]; exact hrow
  have hgetSlot : rowsSlot.val[row.val]'hrowSlot = r1 :=
    vec_set_get_eq_bin self.rows row r1 hrow
  have hchildrenSlot : ∀ r ∈ rowsSlot.val, RowChildren rowsSlot.val.length r := by
    have h := rows_children_set_row_bin self.rows row r1 hchildren hchild1
    exact h
  have hwSlot : rowsWeight rowsSlot ≤ rowsWeight self.rows + 1 := by
    exact rowsWeight_set_le_add_bin self.rows row r1 hrow hw1
  have hdecRows : rowsWeight self.rows ≤ decoderWeight self :=
    rowsWeight_le_decoderWeight_bin self
  by_cases hrep : field.repeated = true
  · rw [ite_eq_left hrep]
    have hloanSlot : alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice request.Row) rowsSlot row =
        Result.ok (rowsSlot.val[row.val]'hrowSlot, rowsSlot.set row) :=
      vec_index_mut_of_lt_bin rowsSlot row hrowSlot
    rw [hloanSlot]
    simp only [bind_ok]
    let r2 : request.Row := rowsSlot.val[row.val]'hrowSlot
    have hgetR2 : r2 = r1 := hgetSlot
    have hchildR2 : RowChildren rowsSlot.val.length r2 :=
      hchildrenSlot r2 (List.getElem_mem hrowSlot)
    have hidxR2 : idx.val < r2.fields.val.length := by
      rw [hgetR2]; exact hidx1
    have hocc : (r2.fields.val[idx.val]'hidxR2).occurrences.val + 1 <
        UScalarTy.Usize.size := by
      have hf := field_occ_le_rowWeight_bin (r := r2)
        (f := r2.fields.val[idx.val]'hidxR2) (List.getElem_mem hidxR2)
      have hr2W : rowWeight r2 ≤ rowsWeight rowsSlot :=
        rowWeight_le_rowsWeight_bin (List.getElem_mem hrowSlot)
      omega
    obtain ⟨innerCount, r4, hcount, hlen4, hw4, hchild4⟩ :=
      binary_row_count_total_weight rowsSlot.val.length r2 idx limit
        hchildR2 hidxR2 hocc
    rw [hcount]
    simp only [bind_ok]
    cases innerCount with
    | Ok u =>
      cases u
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      let rowsCount : alloc.vec.Vec request.Row := rowsSlot.set row r4
      have hlenCount : rowsCount.val.length = rowsSlot.val.length :=
        vec_set_length_bin rowsSlot row r4
      have hrowCount : row.val < rowsCount.val.length := by
        rw [hlenCount]; exact hrowSlot
      have hgetCount : rowsCount.val[row.val]'hrowCount = r4 :=
        vec_set_get_eq_bin rowsSlot row r4 hrowSlot
      have hchildrenCount : ∀ r ∈ rowsCount.val,
          RowChildren rowsCount.val.length r := by
        have h := rows_children_set_row_bin rowsSlot row r4 hchildrenSlot hchild4
        exact h
      have hwCount : rowsWeight rowsCount ≤ rowsWeight rowsSlot + 1 := by
        exact rowsWeight_set_le_add_bin rowsSlot row r4 hrowSlot hw4
      have hiFresh : idx.val < (rowsCount.val[row.val]'hrowCount).fields.val.length := by
        rw [hgetCount, hlen4]
        exact hidxR2
      have hcapFresh : rowsWeight rowsCount + 2 < UScalarTy.Usize.size := by
        omega
      obtain ⟨out, hfreshEq, hwFresh, hframesFresh, hchildFresh,
          hnextFresh, hlenFresh, hmonoFresh⟩ :=
        child_fresh_decoder self rowsCount row field idx hrowCount hiFresh
          hchildrenCount hcapFresh
      refine ⟨.Ok (alloc.vec.Vec.len rowsCount), out, ?_, ?_, hchildFresh, ?_,
        hframesFresh, hnextFresh⟩
      · dsimp only [rowsCount] at hfreshEq ⊢
        exact hfreshEq
      · unfold decoderWeight at hwFresh ⊢
        rw [hframesFresh] at hwFresh ⊢
        have hwCount' : rowsWeight rowsCount ≤ rowsWeight self.rows + 2 := by omega
        omega
      · rw [hlenFresh, hlenCount]
        omega
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok]
      let rowsCount : alloc.vec.Vec request.Row := rowsSlot.set row r4
      have hlenCount : rowsCount.val.length = rowsSlot.val.length :=
        vec_set_length_bin rowsSlot row r4
      have hchildrenCount : ∀ r ∈ rowsCount.val,
          RowChildren rowsCount.val.length r := by
        have h := rows_children_set_row_bin rowsSlot row r4 hchildrenSlot hchild4
        exact h
      have hwCount : rowsWeight rowsCount ≤ rowsWeight rowsSlot + 1 := by
        exact rowsWeight_set_le_add_bin rowsSlot row r4 hrowSlot hw4
      let out : request.binary.Decoder := { self with rows := rowsCount }
      refine ⟨.Err e, out, rfl, ?_, hchildrenCount, ?_, rfl, trivial⟩
      · dsimp only [out, decoderWeight]
        omega
      · dsimp only [out]
        rw [hlenCount, hlenSlot]
        omega
  · rw [ite_eq_right hrep]
    let r2 : request.Row := rowsSlot.val[row.val]'hrowSlot
    have hgetR2 : r2 = r1 := hgetSlot
    have hchildR2 : RowChildren rowsSlot.val.length r2 :=
      hchildrenSlot r2 (List.getElem_mem hrowSlot)
    have hidxR2 : idx.val < r2.fields.val.length := by
      rw [hgetR2]; exact hidx1
    have hidxRowSlot : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice request.Row) rowsSlot row =
        Result.ok r2 := by
      simpa [r2] using
        (AuthzProof.RequestInnerLaws.vec_index_of_lt rowsSlot row hrowSlot)
    rw [hidxRowSlot]
    simp only [bind_ok]
    let f : request.Field := r2.fields.val[idx.val]'hidxR2
    have hfMem : f ∈ r2.fields.val := List.getElem_mem hidxR2
    have hidxF : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice request.Field) r2.fields idx =
        Result.ok f := by
      simpa [f] using
        (AuthzProof.RequestInnerLaws.vec_index_of_lt r2.fields idx hidxR2)
    rw [hidxF]
    simp only [bind_ok]
    have hiFreshSlot : idx.val <
        (rowsSlot.val[row.val]'hrowSlot).fields.val.length := hidxR2
    have hcapFreshSlot : rowsWeight rowsSlot + 2 < UScalarTy.Usize.size := by omega
    obtain ⟨outFresh, hfreshEq, hwFresh, hframesFresh, hchildFresh,
        hnextFresh, hlenFresh, hmonoFresh⟩ :=
      child_fresh_decoder self rowsSlot row field idx hrowSlot hiFreshSlot
        hchildrenSlot hcapFreshSlot
    by_cases hempty : f.values.val.length = 0
    · have his : alloc.vec.Vec.is_empty f.values = Result.ok true := by
        apply alloc.vec.Vec.is_empty_eq_ok_true_iff.mpr
        simp [alloc.vec.Vec.len_val, hempty]
      rw [his]
      simp only [bind_ok]
      refine ⟨.Ok (alloc.vec.Vec.len rowsSlot), outFresh, ?_, ?_, hchildFresh, ?_,
        hframesFresh, hnextFresh⟩
      · exact hfreshEq
      · unfold decoderWeight at hwFresh ⊢
        rw [hframesFresh] at hwFresh ⊢
        omega
      · rw [hlenFresh, hlenSlot]
        omega
    · have hpos : 0 < f.values.val.length := Nat.pos_of_ne_zero hempty
      have his : alloc.vec.Vec.is_empty f.values = Result.ok false := by
        apply alloc.vec.Vec.is_empty_eq_ok_false_iff.mpr
        simp [alloc.vec.Vec.len_val, hpos]
      rw [his]
      simp only [bind_ok]
      let val0 : request.Value := f.values.val[0]'(by simpa using hpos)
      have hidxVal0 : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice request.Value) f.values
          (⟨0, by decide⟩ : Std.Usize) = Result.ok val0 := by
        simpa [val0] using
          (AuthzProof.RequestInnerLaws.vec_index_of_lt f.values
            (⟨0, by decide⟩ : Std.Usize) (by simpa using hpos))
      rw [hidxVal0]
      simp only [bind_ok]
      have hval0Mem : val0 ∈ f.values.val := by
        dsimp only [val0]
        exact List.getElem_mem _
      cases hv0 : val0 with
      | Bytes a =>
        -- fresh branch
        refine ⟨.Ok (alloc.vec.Vec.len rowsSlot), outFresh, ?_, ?_, hchildFresh, ?_,
          hframesFresh, hnextFresh⟩
        · exact hfreshEq
        · unfold decoderWeight at hwFresh ⊢
          rw [hframesFresh] at hwFresh ⊢
          omega
        · rw [hlenFresh, hlenSlot]
          omega
      | Word a =>
        refine ⟨.Ok (alloc.vec.Vec.len rowsSlot), outFresh, ?_, ?_, hchildFresh, ?_,
          hframesFresh, hnextFresh⟩
        · exact hfreshEq
        · unfold decoderWeight at hwFresh ⊢
          rw [hframesFresh] at hwFresh ⊢
          omega
        · rw [hlenFresh, hlenSlot]
          omega
      | Message id =>
        have hidBound : id.val < rowsSlot.val.length := by
          have hmem : request.Value.Message id ∈ f.values.val := by
            have := hval0Mem
            rw [hv0] at this
            exact this
          have hb := hchildR2 f hfMem (request.Value.Message id) hmem
          simp only [ValueChildBound] at hb
          exact hb
        let out : request.binary.Decoder := { self with rows := rowsSlot }
        refine ⟨.Ok id, out, rfl, ?_, hchildrenSlot, ?_, rfl, ?_⟩
        · dsimp only [out, decoderWeight]
          omega
        · dsimp only [out]
          rw [hlenSlot]
          omega
        · exact hidBound



private theorem bin_inv_weight_room (schema : descriptor.schema.Schema)
    (bytesLen : Nat) (d : request.binary.Decoder) (offset : Std.Usize)
    (inv : BinInv schema bytesLen d offset) (hbytes : bytesLen ≤ 4194304) :
    decoderWeight d + 5 < UScalarTy.Usize.size := by
  have hoff := inv.1
  have hw := inv.2.2.1
  rw [usize_size]
  omega

private theorem decoder_push_frame_bin_inv
    (schema : descriptor.schema.Schema) (bytesLen : Nat)
    (d : request.binary.Decoder) (newFrame : request.binary.Frame)
    (offsetNew : Std.Usize)
    (hrowsNonempty : 1 ≤ d.rows.val.length)
    (hchildren : ∀ r ∈ d.rows.val,
      RowChildren d.rows.val.length r)
    (hframeProps : FrameListProps schema bytesLen d.rows.val.length d.frames)
    (hordered : FrameOrdered d.frames)
    (hroom : d.frames.val.length + 1 < UScalarTy.Usize.size)
    (hweightNew : decoderWeight d + 1 ≤ 2 + 16 * offsetNew.val)
    (hEnd : newFrame.end.val ≤ bytesLen)
    (hRow : newFrame.row.val < d.rows.val.length)
    (hMsg : ∀ idx, newFrame.message = some idx →
      idx.val < schema.messages.val.length)
    (hOldOff : ∀ f ∈ d.frames.val, offsetNew.val ≤ f.end.val)
    (hNewOff : offsetNew.val ≤ newFrame.end.val)
    (hOrderAll : ∀ f ∈ d.frames.val, newFrame.end.val ≤ f.end.val) :
    ∃ framesNew : alloc.vec.Vec request.binary.Frame,
      alloc.vec.Vec.push d.frames newFrame = .ok framesNew ∧
      framesNew.val.length = d.frames.val.length + 1 ∧
      BinInv schema bytesLen { d with frames := framesNew } offsetNew := by
  classical
  let framesNew : alloc.vec.Vec request.binary.Frame :=
    ⟨d.frames.val ++ [newFrame], by simpa [List.length_append] using hroom⟩
  have hpush : alloc.vec.Vec.push d.frames newFrame = Result.ok framesNew :=
    alloc.vec.Vec.push_of_lt d.frames newFrame hroom
  have hframeLen : framesNew.val.length = d.frames.val.length + 1 := by
    simp [framesNew]
  refine ⟨framesNew, hpush, hframeLen, ?_⟩
  refine ⟨?_, hrowsNonempty, ?_, hchildren, ?_, ?_, ?_⟩
  · omega
  · have hw : decoderWeight { d with frames := framesNew } =
        rowsWeight d.rows + framesNew.val.length := rfl
    rw [hw, hframeLen]
    unfold decoderWeight at hweightNew
    omega
  · intro f hf
    rcases List.mem_append.mp hf with hold | hnew
    · exact hframeProps f hold
    · simp only [List.mem_singleton] at hnew
      subst hnew
      exact ⟨hEnd, hRow, hMsg⟩
  · apply frame_order_push_bin hordered
    intro y hy
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hy
    have hyMem : y ∈ d.frames.val := by
      rw [hys]; simp
    exact hOrderAll y hyMem
  · intro f hf
    rcases List.mem_append.mp hf with hold | hnew
    · exact hOldOff f hold
    · simp only [List.mem_singleton] at hnew
      subst hnew
      exact hNewOff



private theorem frame_list_props_mono (schema : descriptor.schema.Schema)
    (bytesLen rowsLen rowsLen' : Nat) (frames : alloc.vec.Vec request.binary.Frame)
    (h : FrameListProps schema bytesLen rowsLen frames) (hle : rowsLen ≤ rowsLen') :
    FrameListProps schema bytesLen rowsLen' frames := by
  intro f hf
  obtain ⟨h1, h2, h3⟩ := h f hf
  exact ⟨h1, by omega, h3⟩

private theorem frame_top_le_all
    (d : request.binary.Decoder) (parent : request.binary.Frame)
    (hne : d.frames.val ≠ [])
    (hlast : d.frames.val[d.frames.val.length - 1]'(by
      have hp : 0 < d.frames.val.length := List.length_pos_iff.mpr hne
      omega) = parent)
    (hordered : FrameOrdered d.frames) :
    ∀ f ∈ d.frames.val, parent.end.val ≤ f.end.val := by
  intro f hf
  have hdecomp := frames_last_decomp d parent hne hlast
  have ho : (d.frames.val.dropLast ++ [parent]).Pairwise
      (fun a b : request.binary.Frame => b.end.val ≤ a.end.val) := by
    rw [← hdecomp]
    exact hordered
  have hf' : f ∈ d.frames.val.dropLast ++ [parent] := by
    rw [← hdecomp]
    exact hf
  exact frame_order_top_le_bin ho hf'

theorem binary_decoder_nested_total_inv
    (self : request.binary.Decoder) (schema : descriptor.schema.Schema)
    (parent : request.binary.Frame) (map_entry : Bool)
    (field : descriptor.schema.Column) (item : request.binary.Occurrence)
    (limit : Std.Usize) (offset : Std.Usize) (bytesLen : Nat)
    (inv : BinInv schema bytesLen self offset)
    (hbytes : bytesLen ≤ 4194304)
    (hne : self.frames.val ≠ [])
    (hlast : self.frames.val[self.frames.val.length - 1]'(by
      have hp : 0 < self.frames.val.length := List.length_pos_iff.mpr hne
      omega) = parent)
    (hipos : offset.val < item.start.val)
    (hstartEnd : item.start.val ≤ item.end.val)
    (hiend : item.end.val ≤ parent.end.val) :
    ∃ inner : core.result.Result Std.Usize request.DecodeError,
      ∃ out : request.binary.Decoder,
        request.binary.Decoder.nested self schema parent map_entry field item limit =
          .ok (inner, out) ∧
        (match inner with
         | .Ok newOffset =>
             BinInv schema bytesLen out newOffset ∧
             offset.val < newOffset.val ∧
             decoderWeight out ≤
               decoderWeight self + 16 * (newOffset.val - offset.val) ∧
             out.frames.val.length ≤ self.frames.val.length + 1
         | .Err _ => True) := by
  classical
  unfold request.binary.Decoder.nested
  dsimp only
  obtain ⟨ctr, hct, hctSpec⟩ :=
    binary_child_type_total_spec field schema map_entry
  rw [hct]
  simp only [bind_ok]
  have hroom : decoderWeight self + 5 < UScalarTy.Usize.size :=
    bin_inv_weight_room schema bytesLen self offset inv hbytes
  have hdecomp := frames_last_decomp self parent hne hlast
  have hparentMem : parent ∈ self.frames.val := by
    rw [hdecomp]; simp
  have hparentProps := inv.2.2.2.2.1 parent hparentMem
  have htopAll : ∀ f ∈ self.frames.val, parent.end.val ≤ f.end.val :=
    frame_top_le_all self parent hne hlast inv.2.2.2.2.2.1
  cases ctr with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, bind_ok]
    refine ⟨.Err e, self, rfl, trivial⟩
  | Ok p =>
    rcases p with ⟨message, group⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hmsgLt : message.val < schema.messages.val.length := by
      simpa using hctSpec
    cases group with
    | true =>
      simp only [ite_true]
      by_cases heq : item.encoding = (⟨3, by decide⟩ : Std.U8)
      · have hcond : (item.encoding != (⟨3, by decide⟩ : Std.U8)) = false := by
          simp [heq]
        rw [hcond]
        simp only [Bool.false_eq_true, ite_false]
        have hchildWeight : decoderWeight self + 4 < UScalarTy.Usize.size := by
          omega
        obtain ⟨innerChild, outChild, hchildCall, hwChild, hchildChildren,
            hrowsChild, hframesChild, hinnerChild⟩ :=
          binary_decoder_child_total_weight self parent.row field limit
            hparentProps.2.1 inv.2.2.2.1 hchildWeight
        rw [hchildCall]
        simp only [bind_ok]
        cases innerChild with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, bind_ok]
          refine ⟨.Err e, outChild, rfl, trivial⟩
        | Ok val1 =>
          simp only [bind_ok]
          have hval1Lt : val1.val < outChild.rows.val.length := by
            simpa using hinnerChild
          let newFrame : request.binary.Frame :=
            { message := some message, row := val1, «end» := parent.end,
              delimiter := item.number }
          have hroomPush : outChild.frames.val.length + 1 <
              UScalarTy.Usize.size := by
            have hfl : outChild.frames.val.length = self.frames.val.length := by
              rw [hframesChild]
            have hle : self.frames.val.length ≤ decoderWeight self := by
              unfold decoderWeight; omega
            omega
          have hweightNew : decoderWeight outChild + 1 ≤
              2 + 16 * item.start.val := by
            have hwOld := inv.2.2.1
            have hoff := inv.1
            omega
          have hframePropsOut : FrameListProps schema bytesLen
              outChild.rows.val.length outChild.frames := by
            have h := frame_list_props_mono schema bytesLen self.rows.val.length
              outChild.rows.val.length self.frames inv.2.2.2.2.1 hrowsChild
            simpa [hframesChild] using h
          have horderedOut : FrameOrdered outChild.frames := by
            unfold FrameOrdered
            rw [hframesChild]
            exact inv.2.2.2.2.2.1
          have hNewEnd : newFrame.end.val ≤ bytesLen := by
            have hEq : newFrame.end.val = parent.end.val := by simp [newFrame]
            have hpEnd := hparentProps.1
            omega
          have hNewRow : newFrame.row.val < outChild.rows.val.length := by
            simpa [newFrame] using hval1Lt
          have hNewMsg : ∀ idx, newFrame.message = some idx →
              idx.val < schema.messages.val.length := by
            intro idx hidx
            have hidxEq : idx = message := by
              simpa [newFrame] using hidx.symm
            rw [hidxEq]
            exact hmsgLt
          have hOldOff : ∀ f ∈ outChild.frames.val,
              item.start.val ≤ f.end.val := by
            intro f hf
            have hf' : f ∈ self.frames.val := by
              rw [hframesChild] at hf
              exact hf
            have htopf := htopAll f hf'
            omega
          have hNewOff : item.start.val ≤ newFrame.end.val := by
            have hEq : newFrame.end.val = parent.end.val := by simp [newFrame]
            omega
          have hOrderAll : ∀ f ∈ outChild.frames.val,
              newFrame.end.val ≤ f.end.val := by
            intro f hf
            have hf' : f ∈ self.frames.val := by
              rw [hframesChild] at hf
              exact hf
            have htopf := htopAll f hf'
            have hEq : newFrame.end.val = parent.end.val := by simp [newFrame]
            omega
          obtain ⟨framesNew, hpushFrames, hframesNewLen, hinvOut⟩ :=
            decoder_push_frame_bin_inv schema bytesLen outChild newFrame
              item.start (by omega) hchildChildren hframePropsOut horderedOut
              hroomPush hweightNew hNewEnd hNewRow hNewMsg hOldOff hNewOff
              hOrderAll
          dsimp only [newFrame] at hpushFrames
          rw [hpushFrames]
          simp only [bind_ok]
          let out : request.binary.Decoder := { outChild with frames := framesNew }
          refine ⟨.Ok item.start, out, rfl, ?_⟩
          refine ⟨hinvOut, hipos, ?_, ?_⟩
          · dsimp only [out, decoderWeight]
            rw [hframesNewLen]
            have hdelta : 1 ≤ item.start.val - offset.val := by omega
            have hwO := hwChild
            unfold decoderWeight at hwO
            have hwS := inv.2.2.1
            unfold decoderWeight at hwS
            omega
          · dsimp only [out]
            rw [hframesNewLen, hframesChild]
            omega
      · have hcond : (item.encoding != (⟨3, by decide⟩ : Std.U8)) = true := by
          simp [bne_iff_ne, heq]
        rw [hcond]
        simp only [ite_true]
        have hskipWeight : decoderWeight self + 2 < UScalarTy.Usize.size := by
          omega
        obtain ⟨out, hskip, hinvOut, hwSkip, hfSkip, hrowsSkip⟩ :=
          binary_decoder_skip_total_inv schema bytesLen self parent item offset
            inv hne hlast (by omega) hiend hskipWeight
        rw [hskip]
        simp only [bind_ok]
        refine ⟨.Ok item.end, out, rfl, ?_⟩
        refine ⟨hinvOut, by omega, ?_, hfSkip⟩
        have hdelta : 1 ≤ item.end.val - offset.val := by omega
        omega
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      by_cases heq : item.encoding = (⟨2, by decide⟩ : Std.U8)
      · have hcond : (item.encoding != (⟨2, by decide⟩ : Std.U8)) = false := by
          simp [heq]
        rw [hcond]
        simp only [Bool.false_eq_true, ite_false]
        have hchildWeight : decoderWeight self + 4 < UScalarTy.Usize.size := by
          omega
        obtain ⟨innerChild, outChild, hchildCall, hwChild, hchildChildren,
            hrowsChild, hframesChild, hinnerChild⟩ :=
          binary_decoder_child_total_weight self parent.row field limit
            hparentProps.2.1 inv.2.2.2.1 hchildWeight
        rw [hchildCall]
        simp only [bind_ok]
        cases innerChild with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, bind_ok]
          refine ⟨.Err e, outChild, rfl, trivial⟩
        | Ok val1 =>
          simp only [bind_ok]
          have hval1Lt : val1.val < outChild.rows.val.length := by
            simpa using hinnerChild
          let newFrame : request.binary.Frame :=
            { message := some message, row := val1, «end» := item.end,
              delimiter := (⟨0, by decide⟩ : Std.U32) }
          have hroomPush : outChild.frames.val.length + 1 <
              UScalarTy.Usize.size := by
            have hfl : outChild.frames.val.length = self.frames.val.length := by
              rw [hframesChild]
            have hle : self.frames.val.length ≤ decoderWeight self := by
              unfold decoderWeight; omega
            omega
          have hweightNew : decoderWeight outChild + 1 ≤
              2 + 16 * item.start.val := by
            have hwOld := inv.2.2.1
            have hoff := inv.1
            omega
          have hframePropsOut : FrameListProps schema bytesLen
              outChild.rows.val.length outChild.frames := by
            have h := frame_list_props_mono schema bytesLen self.rows.val.length
              outChild.rows.val.length self.frames inv.2.2.2.2.1 hrowsChild
            simpa [hframesChild] using h
          have horderedOut : FrameOrdered outChild.frames := by
            unfold FrameOrdered
            rw [hframesChild]
            exact inv.2.2.2.2.2.1
          have hNewEnd : newFrame.end.val ≤ bytesLen := by
            have hEq : newFrame.end.val = item.end.val := by simp [newFrame]
            have hpEnd := hparentProps.1
            omega
          have hNewRow : newFrame.row.val < outChild.rows.val.length := by
            simpa [newFrame] using hval1Lt
          have hNewMsg : ∀ idx, newFrame.message = some idx →
              idx.val < schema.messages.val.length := by
            intro idx hidx
            have hidxEq : idx = message := by
              simpa [newFrame] using hidx.symm
            rw [hidxEq]
            exact hmsgLt
          have hOldOff : ∀ f ∈ outChild.frames.val,
              item.start.val ≤ f.end.val := by
            intro f hf
            have hf' : f ∈ self.frames.val := by
              rw [hframesChild] at hf
              exact hf
            have htopf := htopAll f hf'
            omega
          have hNewOff : item.start.val ≤ newFrame.end.val := by
            have hEq : newFrame.end.val = item.end.val := by simp [newFrame]
            omega
          have hOrderAll : ∀ f ∈ outChild.frames.val,
              newFrame.end.val ≤ f.end.val := by
            intro f hf
            have hf' : f ∈ self.frames.val := by
              rw [hframesChild] at hf
              exact hf
            have htopf := htopAll f hf'
            have hEq : newFrame.end.val = item.end.val := by simp [newFrame]
            omega
          obtain ⟨framesNew, hpushFrames, hframesNewLen, hinvOut⟩ :=
            decoder_push_frame_bin_inv schema bytesLen outChild newFrame
              item.start (by omega) hchildChildren hframePropsOut horderedOut
              hroomPush hweightNew hNewEnd hNewRow hNewMsg hOldOff hNewOff
              hOrderAll
          dsimp only [newFrame] at hpushFrames
          rw [hpushFrames]
          simp only [bind_ok]
          let out : request.binary.Decoder := { outChild with frames := framesNew }
          refine ⟨.Ok item.start, out, rfl, ?_⟩
          refine ⟨hinvOut, hipos, ?_, ?_⟩
          · dsimp only [out, decoderWeight]
            rw [hframesNewLen]
            have hdelta : 1 ≤ item.start.val - offset.val := by omega
            have hwO := hwChild
            unfold decoderWeight at hwO
            have hwS := inv.2.2.1
            unfold decoderWeight at hwS
            omega
          · dsimp only [out]
            rw [hframesNewLen, hframesChild]
            omega
      · have hcond : (item.encoding != (⟨2, by decide⟩ : Std.U8)) = true := by
          simp [bne_iff_ne, heq]
        rw [hcond]
        simp only [ite_true]
        have hskipWeight : decoderWeight self + 2 < UScalarTy.Usize.size := by
          omega
        obtain ⟨out, hskip, hinvOut, hwSkip, hfSkip, hrowsSkip⟩ :=
          binary_decoder_skip_total_inv schema bytesLen self parent item offset
            inv hne hlast (by omega) hiend hskipWeight
        rw [hskip]
        simp only [bind_ok]
        refine ⟨.Ok item.end, out, rfl, ?_⟩
        refine ⟨hinvOut, by omega, ?_, hfSkip⟩
        have hdelta : 1 ≤ item.end.val - offset.val := by omega
        omega


private theorem list_map_sum_set_le_add_k_bin {α : Type} (f : α → Nat)
    (l : List α) (i : Nat) (x : α) (h : i < l.length) (k : Nat)
    (hx : f x ≤ f (l[i]'h) + k) :
    ((l.set i x).map f).sum ≤ (l.map f).sum + k := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero =>
      have hx0 : f x ≤ f a + k := by simpa using hx
      simp only [List.set, List.map_cons, List.sum_cons]
      omega
    | succ i =>
      simp only [List.set, List.map_cons, List.sum_cons]
      have hi : i < t.length := Nat.succ_lt_succ_iff.mp h
      have hx' : f x ≤ f (t[i]'hi) + k := by
        have h' := hx
        simp only [List.getElem_cons_succ] at h'
        exact h'
      have hle := ih i hi hx'
      omega

private theorem rowsWeight_set_le_add_k_bin (rows : alloc.vec.Vec request.Row)
    (i : Std.Usize) (newRow : request.Row) (k : Nat)
    (h : i.val < rows.val.length)
    (hrow : rowWeight newRow ≤ rowWeight (rows.val[i.val]'h) + k) :
    rowsWeight (rows.set i newRow) ≤ rowsWeight rows + k := by
  unfold rowsWeight
  simp only [Slice.set]
  have hlen : (rows.val.set i.val newRow).length = rows.val.length := List.length_set
  have hsum := list_map_sum_set_le_add_k_bin rowWeight rows.val i.val newRow h k hrow
  rw [hlen]
  omega

private theorem decoder_row_update_inv
    (self : request.binary.Decoder) (schema : descriptor.schema.Schema)
    (bytesLen : Nat) (parent : request.binary.Frame)
    (item : request.binary.Occurrence) (offset : Std.Usize)
    (inv : BinInv schema bytesLen self offset)
    (hrow : parent.row.val < self.rows.val.length)
    (hipos : offset.val < item.start.val)
    (hstartEnd : item.start.val ≤ item.end.val)
    (hiend : item.end.val ≤ parent.end.val)
    (hparentEnd : parent.end.val ≤ bytesLen)
    (htopAll : ∀ f ∈ self.frames.val, parent.end.val ≤ f.end.val)
    (f : request.Row → Result ((core.result.Result Unit request.DecodeError) ×
      request.Row))
    (k : Nat)
    (hk : k ≤ 16 * (item.end.val - offset.val))
    (hrowOp : ∃ (innerOp : core.result.Result Unit request.DecodeError)
        (ro : request.Row),
      f (self.rows.val[parent.row.val]'hrow) = .ok (innerOp, ro) ∧
      rowWeight ro ≤ rowWeight (self.rows.val[parent.row.val]'hrow) + k ∧
      RowChildren self.rows.val.length ro) :
    ∃ inner : core.result.Result Std.Usize request.DecodeError,
      ∃ out : request.binary.Decoder,
        (do
          let (r1, index_mut_back) ← alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexUsizeSlice request.Row)
            self.rows parent.row
          let (r2, r3) ← f r1
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let v := index_mut_back r3
            Result.ok (core.result.Result.Ok item.end, { self with rows := v })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Std.Usize (core.convert.FromSame request.DecodeError) residual
            let v := index_mut_back r3
            Result.ok (r4, { self with rows := v })) = .ok (inner, out) ∧
        (match inner with
         | .Ok newOffset =>
             newOffset = item.end ∧
             BinInv schema bytesLen out item.end ∧
             offset.val < item.end.val ∧
             decoderWeight out ≤ decoderWeight self +
               16 * (item.end.val - offset.val) ∧
             out.frames.val.length ≤ self.frames.val.length + 1
         | .Err _ => True) := by
  classical
  let r0 : request.Row := self.rows.val[parent.row.val]'hrow
  obtain ⟨innerOp, ro, hrowOpEq, hwOp, hchildOp⟩ := hrowOp
  have hloan := vec_index_mut_of_lt_bin self.rows parent.row hrow
  let rowsNew : Slice request.Row := self.rows.set parent.row ro
  have hlenNew : rowsNew.val.length = self.rows.val.length :=
    vec_set_length_bin self.rows parent.row ro
  have hchildrenNew : ∀ r ∈ rowsNew.val,
      RowChildren rowsNew.val.length r := by
    exact rows_children_set_row_bin self.rows parent.row ro inv.2.2.2.1 hchildOp
  have hwNew : rowsWeight rowsNew ≤ rowsWeight self.rows + k := by
    exact rowsWeight_set_le_add_k_bin self.rows parent.row ro k hrow hwOp
  let out : request.binary.Decoder := { self with rows := rowsNew }
  have hframesOut : out.frames = self.frames := rfl
  have hweightOutDelta : decoderWeight out ≤
      decoderWeight self + 16 * (item.end.val - offset.val) := by
    have hwOut : decoderWeight out =
        rowsWeight rowsNew + self.frames.val.length := rfl
    have hwSelf : decoderWeight self =
        rowsWeight self.rows + self.frames.val.length := rfl
    rw [hwOut, hwSelf]
    omega
  have hinvOut : BinInv schema bytesLen out item.end := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · rw [show out.rows.val.length = self.rows.val.length from hlenNew]
      exact inv.2.1
    · have hwInv := inv.2.2.1
      omega
    · exact hchildrenNew
    · intro fr hfr
      obtain ⟨h1, h2, h3⟩ := inv.2.2.2.2.1 fr hfr
      refine ⟨h1, ?_, h3⟩
      rw [show out.rows.val.length = self.rows.val.length from hlenNew]
      exact h2
    · exact inv.2.2.2.2.2.1
    · intro fr hfr
      have htop := htopAll fr hfr
      omega
  cases innerOp with
  | Err e =>
    refine ⟨.Err e, out, ?_, trivial⟩
    dsimp only [out]
    rw [hloan]
    simp only [bind_ok]
    rw [show f r0 = .ok (core.result.Result.Err e, ro) from hrowOpEq]
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame]
    rfl
  | Ok u =>
    cases u
    refine ⟨.Ok item.end, out, ?_, ?_⟩
    · dsimp only [out]
      rw [hloan]
      simp only [bind_ok]
      rw [show f r0 = .ok (core.result.Result.Ok (), ro) from hrowOpEq]
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      rfl
    · refine ⟨rfl, hinvOut, by omega, hweightOutDelta, by rw [hframesOut]; omega⟩



private theorem split_contents_at (bytes : Slice Std.U8)
    (start end_ : Std.Usize) (hstart : start.val ≤ end_.val)
    (hend : end_.val ≤ bytes.val.length) :
    ∃ pre tail front contents : Slice Std.U8,
      core.slice.Slice.split_at bytes end_ = .ok (pre, tail) ∧
      core.slice.Slice.split_at pre start = .ok (front, contents) ∧
      contents.val.length = end_.val - start.val := by
  obtain ⟨pre, tail, hsplit1, hcat1, hpreLen⟩ :=
    split_at_spec bytes end_ hend
  have hstartPrefix : start.val ≤ pre.val.length := by
    rw [hpreLen]; exact hstart
  obtain ⟨front, contents, hsplit2, hcat2, hfrontLen⟩ :=
    split_at_spec pre start hstartPrefix
  have hcatLen := congrArg List.length hcat2
  simp only [List.length_append, hpreLen, hfrontLen] at hcatLen
  refine ⟨pre, tail, front, contents, hsplit1, hsplit2, ?_⟩
  omega

private theorem consume_take_skip
    (self : request.binary.Decoder) (schema : descriptor.schema.Schema)
    (parent : request.binary.Frame) (item : request.binary.Occurrence)
    (offset : Std.Usize) (bytesLen : Nat)
    (inv : BinInv schema bytesLen self offset)
    (hne : self.frames.val ≠ [])
    (hlast : self.frames.val[self.frames.val.length - 1]'(by
      have hp : 0 < self.frames.val.length := List.length_pos_iff.mpr hne
      omega) = parent)
    (hipos : offset.val < item.start.val)
    (hstartEnd : item.start.val ≤ item.end.val)
    (hiend : item.end.val ≤ parent.end.val)
    (hskipWeight : decoderWeight self + 2 < UScalarTy.Usize.size) :
    ∃ inner : core.result.Result Std.Usize request.DecodeError,
      ∃ out : request.binary.Decoder,
        (do
          let (i, self1) ← request.binary.Decoder.skip self parent item
          Result.ok (core.result.Result.Ok i, self1)) = .ok (inner, out) ∧
        (match inner with
         | .Ok newOffset =>
             BinInv schema bytesLen out newOffset ∧
             offset.val < newOffset.val ∧
             decoderWeight out ≤ decoderWeight self +
               16 * (newOffset.val - offset.val) ∧
             out.frames.val.length ≤ self.frames.val.length + 1
         | .Err _ => True) := by
  classical
  obtain ⟨out, hskip, hinvOut, hwSkip, hfSkip, hrowsSkip⟩ :=
    binary_decoder_skip_total_inv schema bytesLen self parent item offset
      inv hne hlast (by omega) hiend hskipWeight
  refine ⟨.Ok item.end, out, ?_, ?_⟩
  · rw [hskip]
    simp only [bind_ok]
  · refine ⟨hinvOut, by omega, ?_, hfSkip⟩
    have hdelta : 1 ≤ item.end.val - offset.val := by omega
    omega



private theorem bin_inv_weight_packed_room
    (schema : descriptor.schema.Schema) (bytesLen : Nat)
    (d : request.binary.Decoder) (offset : Std.Usize)
    (inv : BinInv schema bytesLen d offset) (hbytes : bytesLen ≤ 4194304)
    (n : Nat) (hn : n ≤ 4194304) :
    decoderWeight d + 3 * n + 5 < UScalarTy.Usize.size := by
  have hoff := inv.1
  have hw := inv.2.2.1
  rw [usize_size]
  omega

private theorem consume_row_outer
    (self : request.binary.Decoder) (schema : descriptor.schema.Schema)
    (bytesLen : Nat) (parent : request.binary.Frame)
    (item : request.binary.Occurrence) (offset : Std.Usize)
    (inv : BinInv schema bytesLen self offset)
    (hrow : parent.row.val < self.rows.val.length)
    (hipos : offset.val < item.start.val)
    (hstartEnd : item.start.val ≤ item.end.val)
    (hiend : item.end.val ≤ parent.end.val)
    (hparentEnd : parent.end.val ≤ bytesLen)
    (htopAll : ∀ f ∈ self.frames.val, parent.end.val ≤ f.end.val)
    (f : request.Row → Result ((core.result.Result Unit request.DecodeError) ×
      request.Row))
    (k : Nat)
    (hk : k ≤ 16 * (item.end.val - offset.val))
    (hrowOp : ∃ (innerOp : core.result.Result Unit request.DecodeError)
        (ro : request.Row),
      f (self.rows.val[parent.row.val]'hrow) = .ok (innerOp, ro) ∧
      rowWeight ro ≤ rowWeight (self.rows.val[parent.row.val]'hrow) + k ∧
      RowChildren self.rows.val.length ro) :
    ∃ inner : core.result.Result Std.Usize request.DecodeError,
      ∃ out : request.binary.Decoder,
        (do
          let (r1, index_mut_back) ← alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexUsizeSlice request.Row)
            self.rows parent.row
          let (r2, r3) ← f r1
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let v := index_mut_back r3
            Result.ok (core.result.Result.Ok item.end, { self with rows := v })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Std.Usize (core.convert.FromSame request.DecodeError) residual
            let v := index_mut_back r3
            Result.ok (r4, { self with rows := v })) = .ok (inner, out) ∧
        (match inner with
         | .Ok newOffset =>
             BinInv schema bytesLen out newOffset ∧
             offset.val < newOffset.val ∧
             decoderWeight out ≤ decoderWeight self +
               16 * (newOffset.val - offset.val) ∧
             out.frames.val.length ≤ self.frames.val.length + 1
         | .Err _ => True) := by
  classical
  obtain ⟨inner, out, hcomp, hprops⟩ :=
    decoder_row_update_inv self schema bytesLen parent item offset inv hrow
      hipos hstartEnd hiend hparentEnd htopAll f k hk hrowOp
  refine ⟨inner, out, hcomp, ?_⟩
  cases inner with
  | Err e => exact trivial
  | Ok newOffset =>
    have hp := hprops
    simp only at hp
    rcases hp with ⟨hEq, hinv, hoffLt, hw, hf⟩
    subst newOffset
    exact ⟨hinv, hoffLt, hw, hf⟩



theorem binary_decoder_consume_total_inv
    (self : request.binary.Decoder) (schema : descriptor.schema.Schema)
    (method : descriptor.Method) (bytes : Slice Std.U8)
    (parent : request.binary.Frame) (item : request.binary.Occurrence)
    (offset : Std.Usize)
    (inv : BinInv schema bytes.val.length self offset)
    (hbytes : bytes.val.length ≤ 4194304)
    (hne : self.frames.val ≠ [])
    (hlast : self.frames.val[self.frames.val.length - 1]'(by
      have hp : 0 < self.frames.val.length := List.length_pos_iff.mpr hne
      omega) = parent)
    (hipos : offset.val < item.start.val)
    (hstartEnd : item.start.val ≤ item.end.val)
    (hiend : item.end.val ≤ parent.end.val) :
    ∃ inner : core.result.Result Std.Usize request.DecodeError,
      ∃ out : request.binary.Decoder,
        request.binary.Decoder.consume self schema method bytes parent item =
          .ok (inner, out) ∧
        (match inner with
         | .Ok newOffset =>
             BinInv schema bytes.val.length out newOffset ∧
             offset.val < newOffset.val ∧
             decoderWeight out ≤ decoderWeight self +
               16 * (newOffset.val - offset.val) ∧
             out.frames.val.length ≤ self.frames.val.length + 1
         | .Err _ => True) := by
  classical
  unfold request.binary.Decoder.consume
  dsimp only
  have hroom : decoderWeight self + 5 < UScalarTy.Usize.size :=
    bin_inv_weight_room schema bytes.val.length self offset inv hbytes
  have hdecomp := frames_last_decomp self parent hne hlast
  have hparentMem : parent ∈ self.frames.val := by
    rw [hdecomp]; simp
  have hparentProps := inv.2.2.2.2.1 parent hparentMem
  have hparentEnd : parent.end.val ≤ bytes.val.length := hparentProps.1
  have hrow : parent.row.val < self.rows.val.length := hparentProps.2.1
  have htopAll : ∀ f ∈ self.frames.val, parent.end.val ≤ f.end.val :=
    frame_top_le_all self parent hne hlast inv.2.2.2.2.2.1
  have hskipWeight : decoderWeight self + 2 < UScalarTy.Usize.size := by omega
  have hdeltaPos : 1 ≤ item.end.val - offset.val := by omega
  let r0 : request.Row := self.rows.val[parent.row.val]'hrow
  have hrowWle : rowWeight r0 ≤ decoderWeight self := by
    have h1 := rowWeight_le_rowsWeight_bin (rows := self.rows) (r := r0)
      (List.getElem_mem hrow)
    have h2 := rowsWeight_le_decoderWeight_bin self
    omega
  have hchild0 : RowChildren self.rows.val.length r0 :=
    inv.2.2.2.1 r0 (List.getElem_mem hrow)
  by_cases hclose : item.encoding = (⟨4, by decide⟩ : Std.U8)
  · rw [ite_eq_left hclose]
    cases hdel : (parent.delimiter != item.number)
    · -- false: pop frame
      simp only [Bool.false_eq_true, ite_false]
      let closed : alloc.vec.Vec request.binary.Frame :=
        ⟨self.frames.val.dropLast, by
          have hb := self.frames.bound
          rw [List.length_dropLast]
          have hp : 0 < self.frames.val.length := List.length_pos_iff.mpr hne
          rw [usize_size] at hb ⊢
          omega⟩
      have hsnoc : self.frames.val = closed.val ++ [parent] := hdecomp
      have hbounds : (closed.val ++ [parent]).length < UScalarTy.Usize.size := by
        rw [← hsnoc]; exact self.frames.bound
      have hframesEq : self.frames =
          (⟨closed.val ++ [parent], hbounds⟩ : alloc.vec.Vec request.binary.Frame) :=
        Slice.val_inj hsnoc
      have hpop : alloc.vec.Vec.pop self.frames = .ok (some parent, closed) := by
        rw [hframesEq]
        exact alloc.vec.Vec.pop_snoc closed parent hbounds
      rw [hpop]
      simp only [bind_ok]
      let out : request.binary.Decoder := { self with frames := closed }
      refine ⟨.Ok item.end, out, rfl, ?_⟩
      have hweightLe : decoderWeight out ≤ decoderWeight self := by
        dsimp only [out, decoderWeight]
        have hlenLe : closed.val.length ≤ self.frames.val.length := by
          change self.frames.val.dropLast.length ≤ self.frames.val.length
          rw [List.length_dropLast]
          omega
        omega
      have hinvOut : BinInv schema bytes.val.length out item.end := by
        refine ⟨?_, inv.2.1, ?_, inv.2.2.2.1, ?_, ?_, ?_⟩
        · omega
        · have hwInv := inv.2.2.1
          omega
        · intro fr hfr
          have hfrMem : fr ∈ self.frames.val := by
            have hm : fr ∈ closed.val ++ [parent] := List.mem_append.mpr (Or.inl hfr)
            rw [hsnoc]
            exact hm
          obtain ⟨h1, h2, h3⟩ := inv.2.2.2.2.1 fr hfrMem
          exact ⟨h1, h2, h3⟩
        · unfold FrameOrdered
          have hord := inv.2.2.2.2.2.1
          unfold FrameOrdered at hord
          rw [hsnoc] at hord
          exact (List.pairwise_append.mp hord).1
        · intro fr hfr
          have hfrMem : fr ∈ self.frames.val := by
            have hm : fr ∈ closed.val ++ [parent] := List.mem_append.mpr (Or.inl hfr)
            rw [hsnoc]
            exact hm
          have htop := htopAll fr hfrMem
          omega
      refine ⟨hinvOut, by omega, ?_, ?_⟩
      · have hwInv := inv.2.2.1
        have := hweightLe
        omega
      · change closed.val.length ≤ self.frames.val.length + 1
        have hlenLe : closed.val.length ≤ self.frames.val.length := by
          change self.frames.val.dropLast.length ≤ self.frames.val.length
          rw [List.length_dropLast]
          omega
        omega
    · -- true: malformed closing delimiter
      simp only [ite_true]
      refine ⟨.Err .Malformed, self, rfl, trivial⟩
  · rw [ite_eq_right hclose]
    cases hpm : parent.message with
    | none =>
      obtain ⟨inner, out, hcomp, hprops⟩ :=
        consume_take_skip self schema parent item offset bytes.val.length inv
          hne hlast hipos hstartEnd hiend hskipWeight
      exact ⟨inner, out, hcomp, hprops⟩
    | some index =>
      dsimp only
      have hidxMsg : index.val < schema.messages.val.length :=
        hparentProps.2.2 index hpm
      have hmsgIndex := AuthzProof.RequestInnerLaws.vec_index_of_lt
        schema.messages index hidxMsg
      rw [hmsgIndex]
      simp only [bind_ok]
      obtain ⟨o, hfield⟩ := schema_message_field_total
        (schema.messages.val[index.val]'hidxMsg) item.number
      rw [hfield]
      simp only [bind_ok]
      cases o with
      | none =>
        obtain ⟨inner, out, hcomp, hprops⟩ :=
          consume_take_skip self schema parent item offset bytes.val.length inv
            hne hlast hipos hstartEnd hiend hskipWeight
        exact ⟨inner, out, hcomp, hprops⟩
      | some column =>
        dsimp only
        obtain ⟨limit, hlimit⟩ := method_item_limit_total method parent.row column.name
        rw [hlimit]
        simp only [bind_ok]
        by_cases hkind : column.kind = (⟨11, by decide⟩ : Std.U8)
        · rw [ite_eq_left hkind]
          obtain ⟨inner, out, hnested, hprops⟩ :=
            binary_decoder_nested_total_inv self schema parent
              (schema.messages.val[index.val]'hidxMsg).map_entry column item
              limit offset bytes.val.length inv hbytes hne hlast hipos
              hstartEnd hiend
          refine ⟨inner, out, ?_, hprops⟩
          rw [hnested]
        · rw [ite_eq_right hkind]
          obtain ⟨encRes, hencEq, _⟩ := AuthzProof.Binary.encoding_total column.kind
          rw [hencEq]
          simp only [bind_ok]
          cases encRes with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, bind_ok]
            refine ⟨.Err e, self, rfl, trivial⟩
          | Ok val =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            have hbytesOk : item.end.val ≤ bytes.val.length := by omega
            by_cases hval2 : val = (⟨2, by decide⟩ : Std.U8)
            · by_cases henc2 : item.encoding = (⟨2, by decide⟩ : Std.U8)
              · -- item encoding 2, val = 2 -> bytes path
                rw [ite_eq_left henc2, ite_eq_left hval2]
                obtain ⟨pre, tail1, front, contents, hsplit1, hsplit2, hlenCont⟩ :=
                  split_contents_at bytes item.start item.end hstartEnd hbytesOk
                rw [hsplit1]
                simp only [bind_ok]
                rw [hsplit2]
                simp only [bind_ok]
                rw [ite_eq_left hval2]
                have hk : 3 ≤ 16 * (item.end.val - offset.val) := by omega
                have hwRow : rowWeight r0 + 3 < UScalarTy.Usize.size := by omega
                obtain ⟨innerR, outR, hrowComp, hrowProps⟩ :=
                  consume_row_outer self schema bytes.val.length parent item offset inv
                    hrow hipos hstartEnd hiend hparentEnd htopAll
                    (fun r => request.binary.Row.bytes r column contents limit)
                    3 hk
                    (by
                      obtain ⟨innerOp, ro, hop, hwro, hcro⟩ :=
                        binary_row_bytes_total_weight self.rows.val.length r0
                          column contents limit hchild0 hwRow
                      exact ⟨innerOp, ro, hop, hwro, hcro⟩)
                refine ⟨innerR, outR, ?_, hrowProps⟩
                exact hrowComp
              · rw [ite_eq_right henc2]
                by_cases heqVal : item.encoding = val
                · rw [ite_eq_left heqVal]
                  have hk : 3 ≤ 16 * (item.end.val - offset.val) := by omega
                  have hwRow : rowWeight r0 + 3 < UScalarTy.Usize.size := by omega
                  obtain ⟨innerR, outR, hrowComp, hrowProps⟩ :=
                    consume_row_outer self schema bytes.val.length parent item offset inv
                      hrow hipos hstartEnd hiend hparentEnd htopAll
                      (fun r => request.binary.Row.numeric r schema column item.word limit)
                      3 hk
                      (by
                        obtain ⟨innerOp, ro, hop, hwro, hcro⟩ :=
                          binary_row_numeric_total_weight self.rows.val.length r0
                            schema column item.word limit hchild0 hwRow
                        exact ⟨innerOp, ro, hop, hwro, hcro⟩)
                  refine ⟨innerR, outR, ?_, hrowProps⟩
                  exact hrowComp
                · rw [ite_eq_right heqVal]
                  obtain ⟨inner, out, hcomp, hprops⟩ :=
                    consume_take_skip self schema parent item offset bytes.val.length inv
                      hne hlast hipos hstartEnd hiend hskipWeight
                  exact ⟨inner, out, hcomp, hprops⟩
            · by_cases henc2 : item.encoding = (⟨2, by decide⟩ : Std.U8)
              · rw [ite_eq_left henc2, ite_eq_right hval2]
                by_cases hrep : column.repeated = true
                · rw [ite_eq_left hrep]
                  obtain ⟨pre, tail1, front, contents, hsplit1, hsplit2, hlenCont⟩ :=
                    split_contents_at bytes item.start item.end hstartEnd hbytesOk
                  rw [hsplit1]
                  simp only [bind_ok]
                  rw [hsplit2]
                  simp only [bind_ok]
                  rw [ite_eq_right hval2]
                  have hlenLe : contents.val.length ≤ 4194304 := by
                    omega
                  have hroomPacked :=
                    bin_inv_weight_packed_room schema bytes.val.length self offset inv
                      hbytes contents.val.length hlenLe
                  have hwRow : rowWeight r0 + 3 * contents.val.length + 3 <
                      UScalarTy.Usize.size := by omega
                  have hk : 3 * contents.val.length + 3 ≤
                      16 * (item.end.val - offset.val) := by omega
                  obtain ⟨innerR, outR, hrowComp, hrowProps⟩ :=
                    consume_row_outer self schema bytes.val.length parent item offset inv
                      hrow hipos hstartEnd hiend hparentEnd htopAll
                      (fun r => request.binary.Row.packed r schema column contents val limit)
                      (3 * contents.val.length + 3) hk
                      (by
                        obtain ⟨innerOp, ro, hop, hwro, hcro⟩ :=
                          binary_row_packed_total_weight self.rows.val.length r0
                            schema column contents val limit hchild0 hwRow
                        have hwroK : rowWeight ro ≤
                            rowWeight r0 + (3 * contents.val.length + 3) := by omega
                        exact ⟨innerOp, ro, hop, hwroK, hcro⟩)
                  refine ⟨innerR, outR, ?_, hrowProps⟩
                  exact hrowComp
                · rw [ite_eq_right hrep]
                  have hneq : ¬ (item.encoding = val) := by
                    intro h
                    apply hval2
                    rw [← h, henc2]
                  rw [ite_eq_right hneq]
                  obtain ⟨inner, out, hcomp, hprops⟩ :=
                    consume_take_skip self schema parent item offset bytes.val.length inv
                      hne hlast hipos hstartEnd hiend hskipWeight
                  exact ⟨inner, out, hcomp, hprops⟩
              · rw [ite_eq_right henc2]
                by_cases heqVal : item.encoding = val
                · rw [ite_eq_left heqVal]
                  have hk : 3 ≤ 16 * (item.end.val - offset.val) := by omega
                  have hwRow : rowWeight r0 + 3 < UScalarTy.Usize.size := by omega
                  obtain ⟨innerR, outR, hrowComp, hrowProps⟩ :=
                    consume_row_outer self schema bytes.val.length parent item offset inv
                      hrow hipos hstartEnd hiend hparentEnd htopAll
                      (fun r => request.binary.Row.numeric r schema column item.word limit)
                      3 hk
                      (by
                        obtain ⟨innerOp, ro, hop, hwro, hcro⟩ :=
                          binary_row_numeric_total_weight self.rows.val.length r0
                            schema column item.word limit hchild0 hwRow
                        exact ⟨innerOp, ro, hop, hwro, hcro⟩)
                  refine ⟨innerR, outR, ?_, hrowProps⟩
                  exact hrowComp
                · rw [ite_eq_right heqVal]
                  obtain ⟨inner, out, hcomp, hprops⟩ :=
                    consume_take_skip self schema parent item offset bytes.val.length inv
                      hne hlast hipos hstartEnd hiend hskipWeight
                  exact ⟨inner, out, hcomp, hprops⟩



private theorem binary_decode_loop_step
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) (st : request.binary.Decoder × Std.Usize)
    (inv : BinInv schema bytes.val.length st.1 st.2)
    (hbytes : bytes.val.length ≤ 4194304) :
    ∃ flow,
      request.binary.decode_loop.body schema method.rpc method.input
        method.disposition method.effect method.requirements method.address
        method.batch method.item_filter method.server_streaming method.writer
        bytes st.1 st.2 = .ok flow ∧
      (match flow with
       | .cont next =>
           BinInv schema bytes.val.length next.1 next.2 ∧
           (2 * (bytes.val.length - next.2.val) + next.1.frames.val.length <
            2 * (bytes.val.length - st.2.val) + st.1.frames.val.length)
       | .done res =>
           (match res with
            | .Ok message =>
                1 ≤ message.rows.val.length ∧
                (∀ r ∈ message.rows.val,
                  RowChildren message.rows.val.length r) ∧
                rowsWeight message.rows ≤ 2 + 16 * bytes.val.length
            | .Err _ => True)) := by
  classical
  rcases st with ⟨d, off⟩
  dsimp only at inv ⊢
  unfold request.binary.decode_loop.body
  dsimp only
  by_cases hemp : d.frames.val = []
  · have his : alloc.vec.Vec.is_empty d.frames = .ok true := by
      simp [alloc.vec.Vec.is_empty, hemp]
    rw [his]
    simp only [bind_ok, ite_true]
    refine ⟨.done (.Ok { rows := d.rows }), rfl, ?_⟩
    refine ⟨inv.2.1, inv.2.2.2.1, ?_⟩
    change rowsWeight d.rows ≤ 2 + 16 * bytes.val.length
    have hle : rowsWeight d.rows ≤ decoderWeight d := by unfold decoderWeight; omega
    have hw := inv.2.2.1
    have hoff := inv.1
    omega
  · have hpos : 0 < d.frames.val.length := List.length_pos_iff.mpr hemp
    have his : alloc.vec.Vec.is_empty d.frames = .ok false :=
      alloc.vec.Vec.is_empty_eq_ok_false_iff.mpr
        (by simpa [alloc.vec.Vec.len_val] using hpos)
    rw [his]
    simp only [bind_ok, Bool.false_eq_true, ite_false]
    have hroomSub : (⟨1, by decide⟩ : Std.Usize).val ≤
        (alloc.vec.Vec.len d.frames).val := by
      simp only [alloc.vec.Vec.len_val]
      omega
    have hsub : (alloc.vec.Vec.len d.frames - (⟨1, by decide⟩ : Std.Usize)) =
        Result.ok ⟨d.frames.val.length - 1, by
          have hb := d.frames.bound
          rw [usize_size] at hb ⊢
          omega⟩ := by
      exact UScalar.sub_of_le (alloc.vec.Vec.len d.frames)
        (⟨1, by decide⟩ : Std.Usize) hroomSub
    have hidxBound : d.frames.val.length - 1 < UScalarTy.Usize.size := by
      have hb := d.frames.bound
      rw [usize_size] at hb ⊢
      omega
    let fidx : Std.Usize := ⟨d.frames.val.length - 1, hidxBound⟩
    let frame : request.binary.Frame :=
      d.frames.val[fidx.val]'(by
        change d.frames.val.length - 1 < d.frames.val.length
        have hp : 0 < d.frames.val.length := hpos
        omega)
    have hlastEq : d.frames.val[d.frames.val.length - 1]'(by
        have hp : 0 < d.frames.val.length := hpos
        omega) = frame := rfl
    have hidxLast : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice request.binary.Frame)
        d.frames fidx = .ok frame := by
      have h := AuthzProof.RequestInnerLaws.vec_index_of_lt d.frames fidx
        (by
          change d.frames.val.length - 1 < d.frames.val.length
          omega)
      simpa [frame, fidx] using h
    rw [hsub]
    simp only [bind_ok]
    rw [hidxLast]
    simp only [bind_ok]
    have hframeMem : frame ∈ d.frames.val := by
      have hm : d.frames.val[d.frames.val.length - 1]'(by
          have hp : 0 < d.frames.val.length := hpos
          omega) ∈ d.frames.val :=
        List.getElem_mem (by
          have hp : 0 < d.frames.val.length := hpos
          omega)
      simpa [hlastEq] using hm
    have hframeEnd : frame.end.val ≤ bytes.val.length :=
      (inv.2.2.2.2.1 frame hframeMem).1
    have hoffFrame : off.val ≤ frame.end.val :=
      inv.2.2.2.2.2.2 frame hframeMem
    by_cases hoffEq : off = frame.end
    · rw [ite_eq_left hoffEq]
      cases hdel : (frame.delimiter != (⟨0, by decide⟩ : Std.U32))
      · -- false: pop
        simp only [Bool.false_eq_true, ite_false]
        have hsnoc : d.frames.val =
            (d.frames.val.dropLast) ++ [frame] :=
          frames_last_decomp d frame hemp hlastEq
        let closed : alloc.vec.Vec request.binary.Frame :=
          ⟨d.frames.val.dropLast, by
            have hb := d.frames.bound
            rw [List.length_dropLast]
            rw [usize_size] at hb ⊢
            omega⟩
        have hsnoc' : d.frames.val = closed.val ++ [frame] := hsnoc
        have hbounds : (closed.val ++ [frame]).length < UScalarTy.Usize.size := by
          rw [← hsnoc']; exact d.frames.bound
        have hframesEq : d.frames =
            (⟨closed.val ++ [frame], hbounds⟩ :
              alloc.vec.Vec request.binary.Frame) :=
          Slice.val_inj hsnoc'
        have hpop : alloc.vec.Vec.pop d.frames = .ok (some frame, closed) := by
          rw [hframesEq]
          exact alloc.vec.Vec.pop_snoc closed frame hbounds
        rw [hpop]
        simp only [bind_ok]
        refine ⟨.cont ({ d with frames := closed }, off), rfl, ?_⟩
        have hweightLe : decoderWeight { d with frames := closed } ≤
            decoderWeight d := by
          dsimp only [decoderWeight]
          have hlenLe : closed.val.length ≤ d.frames.val.length := by
            change d.frames.val.dropLast.length ≤ d.frames.val.length
            rw [List.length_dropLast]
            omega
          omega
        have hinvOut : BinInv schema bytes.val.length
            { d with frames := closed } off := by
          refine ⟨inv.1, inv.2.1, ?_, inv.2.2.2.1, ?_, ?_, ?_⟩
          · have hw := inv.2.2.1
            omega
          · intro fr hfr
            have hfrMem : fr ∈ d.frames.val := by
              have hm : fr ∈ closed.val ++ [frame] :=
                List.mem_append.mpr (Or.inl hfr)
              rw [hsnoc']
              exact hm
            exact inv.2.2.2.2.1 fr hfrMem
          · unfold FrameOrdered
            have hord := inv.2.2.2.2.2.1
            unfold FrameOrdered at hord
            rw [hsnoc'] at hord
            exact (List.pairwise_append.mp hord).1
          · intro fr hfr
            have hfrMem : fr ∈ d.frames.val := by
              have hm : fr ∈ closed.val ++ [frame] :=
                List.mem_append.mpr (Or.inl hfr)
              rw [hsnoc']
              exact hm
            exact inv.2.2.2.2.2.2 fr hfrMem
        refine ⟨hinvOut, ?_⟩
        have hlenClosed : closed.val.length = d.frames.val.length - 1 := by
          change d.frames.val.dropLast.length = d.frames.val.length - 1
          rw [List.length_dropLast]
        dsimp only
        omega
      · -- true: malformed delimiter
        simp only [ite_true]
        refine ⟨.done (.Err .Malformed), rfl, trivial⟩
    · rw [ite_eq_right hoffEq]
      obtain ⟨occRes, hoccCall, hoccSpec⟩ :=
        binary_occurrence_total_props bytes off frame.end hoffFrame hframeEnd
      rw [hoccCall]
      simp only [bind_ok]
      cases occRes with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_ok]
        refine ⟨.done (.Err e), rfl, trivial⟩
      | Ok item =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        rcases hoccSpec with
          ⟨hOccPos, hOccEndPos, hStartEnd, hEndFrame, hEncLt⟩
        obtain ⟨inner, out, hconsume, hprops⟩ :=
          binary_decoder_consume_total_inv d schema method bytes frame item off
            inv hbytes hemp hlastEq hOccPos hStartEnd hEndFrame
        rw [hconsume]
        simp only [bind_ok]
        cases inner with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, bind_ok]
          refine ⟨.done (.Err e), rfl, trivial⟩
        | Ok newOffset =>
          simp only [bind_ok]
          rcases hprops with ⟨hinvOut, hoffLt, hwOut, hfOut⟩
          refine ⟨.cont (out, newOffset), rfl, ?_⟩
          refine ⟨hinvOut, ?_⟩
          have hnewLe : newOffset.val ≤ bytes.val.length := hinvOut.1
          dsimp only
          omega



theorem binary_decode_loop_total_spec
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) (hbytes : bytes.val.length ≤ 4194304) :
    ∀ (decoder : request.binary.Decoder) (offset : Std.Usize),
      BinInv schema bytes.val.length decoder offset →
      ∃ res : core.result.Result request.Message request.DecodeError,
        request.binary.decode_loop schema method.rpc method.input
          method.disposition method.effect method.requirements method.address
          method.batch method.item_filter method.server_streaming method.writer
          bytes decoder offset = .ok res ∧
        (match res with
         | .Ok message =>
             1 ≤ message.rows.val.length ∧
             (∀ r ∈ message.rows.val,
               RowChildren message.rows.val.length r) ∧
             rowsWeight message.rows ≤ 2 + 16 * bytes.val.length
         | .Err _ => True) := by
  classical
  let stateTy := request.binary.Decoder × Std.Usize
  let body : stateTy → Result (ControlFlow stateTy
      (core.result.Result request.Message request.DecodeError)) :=
    fun st => request.binary.decode_loop.body schema method.rpc method.input
      method.disposition method.effect method.requirements method.address
      method.batch method.item_filter method.server_streaming method.writer
      bytes st.1 st.2
  let Inv : stateTy → Prop := fun st =>
    BinInv schema bytes.val.length st.1 st.2
  let rank : stateTy → Nat := fun st =>
    2 * (bytes.val.length - st.2.val) + st.1.frames.val.length
  let Post : core.result.Result request.Message request.DecodeError → Prop :=
    fun res =>
      match res with
      | .Ok message =>
          1 ≤ message.rows.val.length ∧
          (∀ r ∈ message.rows.val,
            RowChildren message.rows.val.length r) ∧
          rowsWeight message.rows ≤ 2 + 16 * bytes.val.length
      | .Err _ => True
  have hstep := fun (st : stateTy) (hst : Inv st) =>
    binary_decode_loop_step schema method bytes st hst hbytes
  have hbody : ∀ st, Inv st → ∃ flow, body st = .ok flow := by
    intro st hst
    obtain ⟨flow, hf, _⟩ := hstep st hst
    exact ⟨flow, hf⟩
  have hInv : ∀ st, Inv st → ∀ nxt,
      body st = .ok (.cont nxt) → Inv nxt := by
    intro st hst nxt hc
    obtain ⟨flow, hf, hs⟩ := hstep st hst
    change request.binary.decode_loop.body schema method.rpc method.input
      method.disposition method.effect method.requirements method.address
      method.batch method.item_filter method.server_streaming method.writer
      bytes st.1 st.2 = Result.ok (ControlFlow.cont nxt) at hc
    rw [hf] at hc
    cases hc
    exact hs.1
  have hrank : ∀ st nxt, Inv st → body st = .ok (.cont nxt) →
      rank nxt < rank st := by
    intro st nxt hst hc
    obtain ⟨flow, hf, hs⟩ := hstep st hst
    change request.binary.decode_loop.body schema method.rpc method.input
      method.disposition method.effect method.requirements method.address
      method.batch method.item_filter method.server_streaming method.writer
      bytes st.1 st.2 = Result.ok (ControlFlow.cont nxt) at hc
    rw [hf] at hc
    cases hc
    exact hs.2
  have hfit : ∀ st, Inv st → rank st + 1 ≤ LoopBound.steps st := by
    intro st hst
    rcases st with ⟨d, off⟩
    change BinInv schema bytes.val.length d off at hst
    change 2 * (bytes.val.length - off.val) + d.frames.val.length + 1 ≤
      LoopBound.steps (d, off)
    have hoffB := hst.1
    have hw := hst.2.2.1
    have hframesLe : d.frames.val.length ≤ decoderWeight d := by
      unfold decoderWeight; omega
    simp only [LoopBound.steps]
    rw [usize_size]
    omega
  have hdone : ∀ st res, Inv st → body st = .ok (.done res) → Post res := by
    intro st res hst hd
    obtain ⟨flow, hf, hs⟩ := hstep st hst
    change request.binary.decode_loop.body schema method.rpc method.input
      method.disposition method.effect method.requirements method.address
      method.batch method.item_filter method.server_streaming method.writer
      bytes st.1 st.2 = Result.ok (ControlFlow.done res) at hd
    rw [hf] at hd
    cases hd
    exact hs
  have hloop := loop_total_of_invariant_post body Inv rank Post
    hInv hfit hbody hrank hdone
  intro decoder offset hinv
  obtain ⟨res, hres, hpost⟩ := hloop (decoder, offset) hinv
  refine ⟨res, ?_, hpost⟩
  simpa [body, request.binary.decode_loop] using hres



theorem binary_decode_small_exact
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) (small : bytes.val.length ≤ 4194304) :
    ∃ res : core.result.Result request.Message request.DecodeError,
      request.binary.decode schema method bytes = .ok res ∧
      (match res with
       | .Ok message =>
           1 ≤ message.rows.val.length ∧
           (∀ r ∈ message.rows.val,
             RowChildren message.rows.val.length r) ∧
           rowsWeight message.rows ≤ 2 + 16 * bytes.val.length
       | .Err _ => True) := by
  classical
  unfold request.binary.decode
  dsimp only
  have hnot : ¬ (Slice.len bytes > (⟨4194304, by decide⟩ : Std.Usize)) := by
    show ¬ (bytes.val.length > 4194304)
    omega
  rw [ite_eq_right hnot]
  obtain ⟨mid, hmid, hmidSpec⟩ := binary_message_id_total_bounds schema method.input
  rw [hmid]
  simp only [bind_ok]
  cases mid with
  | Err e =>
    refine ⟨.Err e, ?_, trivial⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame]
  | Ok root =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hrootLt : root.val < schema.messages.val.length := by
      simpa using hmidSpec
    obtain ⟨emptyRow, hEmpty, hfields, hunk, hwEmpty⟩ := binary_row_empty_spec
    let blen : Std.Usize := Slice.len bytes
    have hblenVal : blen.val = bytes.val.length := rfl
    let rowsVec : alloc.vec.Vec request.Row :=
      ⟨[emptyRow], by
        show 1 < UScalarTy.Usize.size
        rw [usize_size]; decide⟩
    have hrowsPush : alloc.vec.Vec.push (alloc.vec.Vec.new request.Row) emptyRow =
        Result.ok rowsVec := by
      have h := alloc.vec.Vec.push_of_lt (alloc.vec.Vec.new request.Row) emptyRow
        (by
          show 0 + 1 < UScalarTy.Usize.size
          rw [usize_size]; decide)
      simpa [rowsVec, alloc.vec.Vec.new] using h
    let rootFrame : request.binary.Frame :=
      { message := some root, row := (⟨0, by decide⟩ : Std.Usize),
        «end» := blen, delimiter := (⟨0, by decide⟩ : Std.U32) }
    let framesVec : alloc.vec.Vec request.binary.Frame :=
      ⟨[rootFrame], by
        show 1 < UScalarTy.Usize.size
        rw [usize_size]; decide⟩
    have hframesPush : alloc.vec.Vec.push (alloc.vec.Vec.new request.binary.Frame)
        rootFrame = Result.ok framesVec := by
      have h := alloc.vec.Vec.push_of_lt (alloc.vec.Vec.new request.binary.Frame)
        rootFrame (by
          show 0 + 1 < UScalarTy.Usize.size
          rw [usize_size]; decide)
      simpa [framesVec, alloc.vec.Vec.new] using h
    let decoder0 : request.binary.Decoder :=
      { rows := rowsVec, frames := framesVec }
    have hchildrenRowsVec : ∀ r ∈ rowsVec.val,
        RowChildren rowsVec.val.length r := by
      intro r hr
      simp only [rowsVec, List.mem_singleton] at hr
      subst r
      intro f hf
      simp only [hfields] at hf
      simp at hf
    have hrowsWeightVec : rowsWeight rowsVec = 1 := by
      unfold rowsWeight
      simp only [rowsVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.length_cons, List.length_nil]
      omega
    have hframesProps : FrameListProps schema bytes.val.length rowsVec.val.length
        framesVec := by
      intro f hf
      simp only [framesVec, List.mem_singleton] at hf
      subst hf
      refine ⟨?_, ?_, ?_⟩
      · show blen.val ≤ bytes.val.length
        exact Nat.le_refl _
      · show (0 : Nat) < rowsVec.val.length
        simp [rowsVec]
      · intro idx hidx
        simp only [rootFrame] at hidx
        have hidxEq : idx = root := by
          injection hidx with hidx'
          exact hidx'.symm
        rw [hidxEq]
        exact hrootLt
    have horderedFrames : FrameOrdered framesVec := by
      unfold FrameOrdered
      simp [framesVec]
    have hoffsetFrames : FrameOffsetBound (⟨0, by decide⟩ : Std.Usize) framesVec := by
      intro f hf
      simp only [framesVec, List.mem_singleton] at hf
      subst hf
      show (0 : Nat) ≤ blen.val
      omega
    have hinv0 : BinInv schema bytes.val.length decoder0
        (⟨0, by decide⟩ : Std.Usize) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show (0 : Nat) ≤ bytes.val.length
        omega
      · show 1 ≤ rowsVec.val.length
        simp [rowsVec]
      · unfold decoderWeight
        simp only [decoder0]
        rw [hrowsWeightVec]
        simp only [framesVec, List.length_cons, List.length_nil]
        omega
      · exact hchildrenRowsVec
      · exact hframesProps
      · exact horderedFrames
      · exact hoffsetFrames
    obtain ⟨res, hloop, hpost⟩ :=
      binary_decode_loop_total_spec schema method bytes small decoder0
        (⟨0, by decide⟩ : Std.Usize) hinv0
    refine ⟨res, ?_, hpost⟩
    rw [hEmpty]
    simp only [bind_ok]
    rw [hrowsPush]
    simp only [bind_ok]
    rw [hframesPush]
    simp only [bind_ok]
    exact hloop

theorem binary_decode_total
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) :
    Total (request.binary.decode schema method bytes) := by
  by_cases big : 4194304 < bytes.val.length
  · refine ⟨.Err .TooLarge, ?_⟩
    exact AuthzProof.RequestTotalLaws.binary_decode_too_large schema method bytes big
  · have small : bytes.val.length ≤ 4194304 := by omega
    obtain ⟨res, hres, _⟩ := binary_decode_small_exact schema method bytes small
    exact ⟨res, hres⟩

theorem binary_decode_total_complete
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) :
    Total (request.binary.decode schema method bytes) :=
  binary_decode_total schema method bytes

theorem binary_decode_exact_relation
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) :
    Total (request.binary.decode schema method bytes) ∧
    (4194304 < bytes.val.length →
      request.binary.decode schema method bytes = .ok (.Err .TooLarge)) ∧
    (bytes.val.length ≤ 4194304 →
      ∃ res : core.result.Result request.Message request.DecodeError,
        request.binary.decode schema method bytes = .ok res ∧
        (match res with
         | .Ok message =>
             1 ≤ message.rows.val.length ∧
             (∀ r ∈ message.rows.val,
               RowChildren message.rows.val.length r) ∧
             rowsWeight message.rows ≤ 2 + 16 * bytes.val.length
         | .Err _ => True)) := by
  refine ⟨binary_decode_total schema method bytes, ?_, ?_⟩
  · intro big
    exact AuthzProof.RequestTotalLaws.binary_decode_too_large schema method bytes big
  · intro small
    exact binary_decode_small_exact schema method bytes small



-- ---------------------------------------------------------------------------
-- Exact refusal and boundary branches

theorem binary_decode_too_large_exact
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) (big : 4194304 < bytes.val.length) :
    request.binary.decode schema method bytes = .ok (.Err .TooLarge) :=
  AuthzProof.RequestTotalLaws.binary_decode_too_large schema method bytes big

theorem binary_decode_message_id_error_exact
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) (e : request.DecodeError)
    (small : bytes.val.length ≤ 4194304)
    (hmid : request.binary.message_id schema method.input = .ok (.Err e)) :
    request.binary.decode schema method bytes = .ok (.Err e) :=
  AuthzProof.RequestTotalLaws.binary_decode_message_id_error
    schema method bytes e small hmid

theorem binary_encoding_unknown_exact
    (kind : Std.U8)
    (h : kind.val = 0 ∨ kind.val = 10 ∨ kind.val = 11 ∨ 19 ≤ kind.val) :
    request.binary.encoding kind = .ok (.Err .UnknownType) :=
  (AuthzProof.Binary.encoding_iff kind (.Err .UnknownType)).mpr (.unknown h)

theorem binary_child_type_missing_exact
    (field : descriptor.schema.Column) (schema : descriptor.schema.Schema)
    (map_entry : Bool) (h : field.type_name = none) :
    request.binary.Column.child_type field schema map_entry =
      .ok (.Err .UnknownType) := by
  unfold request.binary.Column.child_type
  rw [h]

theorem binary_decoder_consume_close_malformed_exact
    (self : request.binary.Decoder) (schema : descriptor.schema.Schema)
    (method : descriptor.Method) (bytes : Slice Std.U8)
    (parent : request.binary.Frame) (item : request.binary.Occurrence)
    (henc : item.encoding = (⟨4, by decide⟩ : Std.U8))
    (hdel : (parent.delimiter != item.number) = true) :
    request.binary.Decoder.consume self schema method bytes parent item =
      .ok (.Err .Malformed, self) := by
  unfold request.binary.Decoder.consume
  rw [ite_eq_left henc]
  rw [hdel]
  simp only [ite_true]

theorem binary_row_count_limit_exact
    (self : request.Row) (index limit : Std.Usize)
    (hidx : index.val < self.fields.val.length)
    (hlimit : (self.fields.val[index.val]'hidx).occurrences = limit) :
    request.binary.Row.count self index limit =
      .ok (.Err .TooManyItems, self) := by
  unfold request.binary.Row.count
  have hloan := vec_index_mut_of_lt_bin self.fields index hidx
  rw [hloan]
  simp only [bind_ok]
  have hback : self.fields.set index (self.fields.val[index.val]'hidx) =
      self.fields := by
    apply Slice.val_inj
    simp [Slice.set, List.set_getElem_self hidx]
  simp only [hlimit, ite_true, hback]

theorem binary_decode_loop_empty_frames_exact
    (schema : descriptor.schema.Schema)
    (t t1 : name.Text) (d : descriptor.Disposition)
    (me : descriptor.MethodEffect)
    (v : alloc.vec.Vec descriptor.Requirement)
    (o : Option descriptor.Address) (o1 : Option descriptor.Batch)
    (o2 : Option descriptor.Permission) (b : Bool)
    (o3 : Option guards.Writer) (bytes : Slice Std.U8)
    (decoder : request.binary.Decoder) (offset : Std.Usize)
    (hempty : decoder.frames.val = []) :
    request.binary.decode_loop schema t t1 d me v o o1 o2 b o3 bytes decoder offset =
      .ok (.Ok { rows := decoder.rows }) :=
  AuthzProof.RequestInnerLaws.binary_decode_loop_frames_empty
    schema t t1 d me v o o1 o2 b o3 bytes decoder offset hempty

theorem binary_decode_loop_malformed_exact
    (schema : descriptor.schema.Schema)
    (t t1 : name.Text) (d : descriptor.Disposition)
    (me : descriptor.MethodEffect)
    (v : alloc.vec.Vec descriptor.Requirement)
    (o : Option descriptor.Address) (o1 : Option descriptor.Batch)
    (o2 : Option descriptor.Permission) (b : Bool)
    (o3 : Option guards.Writer) (bytes : Slice Std.U8)
    (decoder : request.binary.Decoder) (offset : Std.Usize)
    (frame : request.binary.Frame)
    (hne : decoder.frames.val ≠ [])
    (hlast : decoder.frames.val[decoder.frames.val.length - 1]'(by
      have hp : 0 < decoder.frames.val.length := List.length_pos_iff.mpr hne
      omega) = frame)
    (hoff : offset = frame.end)
    (hdelim : frame.delimiter ≠ (⟨0, by decide⟩ : Std.U32)) :
    request.binary.decode_loop schema t t1 d me v o o1 o2 b o3 bytes decoder offset =
      .ok (.Err .Malformed) :=
  AuthzProof.RequestInnerLaws.binary_decode_loop_malformed
    schema t t1 d me v o o1 o2 b o3 bytes decoder offset frame hne hlast hoff hdelim


end AuthzProof.RequestBinaryComplete
