module
public import AuthzProof.ShapeBound

/-! Standalone schema size and options bounds derived directly from raw
    descriptor bytes on the fresh translation (`Generated.lean`).

    Key accounting identity:
    - Every decoded `wire.Field` consumes at least `1 + fieldBytes f` bytes
      of input (and every `.Bytes b` field consumes at least `2 + b.val.length`
      bytes: ≥1 tag byte + ≥1 length byte + payload).
    - Consequently, `Record.parse input = .ok (.Ok r)` implies
      `r.fields.val.length + allBytes r.fields.val ≤ input.val.length`
      and `input.val.length ≤ 16777216`.
    - For `Schema.read_level` / `read_types`, the potential
      `schema.messages.val.length + schemaFields schema + levelBudget level`
      never increases, so every message and field in a decoded schema is paid
      for by distinct bytes of the descriptor input.
    - Combined with `ShapeBound.shape_members`, every writer's guard shape
      in any interpreted catalog fits well within `flowBound` and `Usize`. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaTotalBound
open AuthzProof.ShapeBound

def fieldBytes (f : wire.Field) : Nat :=
  match f.value with
  | .Bytes b => b.val.length
  | _ => 0

def allBytes (fields : List wire.Field) : Nat :=
  (fields.map fieldBytes).sum

/-- Tighter byte budget per field: every field costs ≥1 tag byte, and every
    `.Bytes b` field costs ≥2 bytes (tag + length) plus payload bytes. -/
def fieldCost (f : wire.Field) : Nat :=
  match f.value with
  | .Bytes b => 2 + b.val.length
  | _ => 1

def allCost (fields : List wire.Field) : Nat :=
  (fields.map fieldCost).sum

theorem allBytes_nil : allBytes [] = 0 := rfl
theorem allCost_nil : allCost [] = 0 := rfl

theorem allBytes_cons (f : wire.Field) (fs : List wire.Field) :
    allBytes (f :: fs) = fieldBytes f + allBytes fs := rfl

theorem allCost_cons (f : wire.Field) (fs : List wire.Field) :
    allCost (f :: fs) = fieldCost f + allCost fs := rfl

theorem allBytes_append (a b : List wire.Field) :
    allBytes (a ++ b) = allBytes a + allBytes b := by
  simp [allBytes, List.map_append, List.sum_append]

theorem allCost_append (a b : List wire.Field) :
    allCost (a ++ b) = allCost a + allCost b := by
  simp [allCost, List.map_append, List.sum_append]

theorem fieldCost_ge_one_plus_bytes (f : wire.Field) :
    1 + fieldBytes f ≤ fieldCost f := by
  cases f with
  | mk _ v =>
    cases v <;> simp [fieldBytes, fieldCost] <;> omega

theorem len_add_allBytes_le_allCost (fs : List wire.Field) :
    fs.length + allBytes fs ≤ allCost fs := by
  induction fs with
  | nil => simp [allBytes, allCost]
  | cons f fs ih =>
    have hf := fieldCost_ge_one_plus_bytes f
    simp only [List.length_cons, allBytes_cons, allCost_cons]
    omega

theorem fieldBytes_le_allBytes {f : wire.Field} {fs : List wire.Field}
    (hmem : f ∈ fs) : fieldBytes f ≤ allBytes fs := by
  induction fs with
  | nil => cases hmem
  | cons x xs ih =>
    rw [allBytes_cons]
    rcases List.mem_cons.mp hmem with rfl | h
    · omega
    · have := ih h; omega

theorem allBytes_le_allCost (fs : List wire.Field) :
    allBytes fs ≤ allCost fs := by
  have := len_add_allBytes_le_allCost fs; omega

theorem len_le_allCost (fs : List wire.Field) :
    fs.length ≤ allCost fs := by
  have := len_add_allBytes_le_allCost fs; omega

theorem fieldBytes_eq_bytes {f : wire.Field} {b : Slice Std.U8}
    (h : f.value = .Bytes b) : fieldBytes f = b.val.length := by
  simp [fieldBytes, h]

theorem fieldCost_eq_bytes {f : wire.Field} {b : Slice Std.U8}
    (h : f.value = .Bytes b) : fieldCost f = 2 + b.val.length := by
  simp [fieldCost, h]

/-! ### Wire-level byte accounting -/

theorem varint_width_bounds {input : Slice Std.U8} {width : Std.Usize} {val : Std.U64}
    (h : wire.varint input = .ok (.Ok (width, val))) :
    1 ≤ width.val ∧ width.val ≤ input.val.length := by
  unfold wire.varint wire.varint_loop at h
  simp only [core.slice.iter.into_iter_eq_ok, bind_ok] at h
  have all : ∀ (r : core.result.Result (Std.Usize × Std.U64) wire.Error),
      loop (fun (it, w, p, v) => wire.varint_loop.body it w p v)
        ((⟨input.val⟩ : core.slice.iter.Iter Std.U8), (⟨0, by decide⟩ : Std.Usize),
         (⟨1, by decide⟩ : Std.U64), (⟨0, by decide⟩ : Std.U64)) = .ok r →
      ∀ w v, r = .Ok (w, v) → 1 ≤ w.val ∧ w.val ≤ input.val.length := by
    intro r hr
    refine loop_invariant
      (body := fun (it, w, p, v) => wire.varint_loop.body it w p v)
      (I := fun (it, w, _, _) => w.val + it.remaining.length = input.val.length)
      (Q := fun r => ∀ w v, r = .Ok (w, v) → 1 ≤ w.val ∧ w.val ≤ input.val.length)
      ?_ ?_ (by simp) hr
    · rintro ⟨⟨xs⟩, w, p, v⟩ ⟨⟨xs'⟩, w', p', v'⟩ hlen hb
      unfold wire.varint_loop.body at hb
      cases xs with
      | nil =>
        simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok] at hb
        cases hb
      | cons b bs =>
        simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
        split at hb
        · split at hb
          · cases hb
          · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
            obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
            obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
            obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
            obtain ⟨w1, hw1, hb⟩ := bind_ok_iff.mp hb
            split at hb
            · cases hb
            · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
              cases hb
              have := UScalar.add_eq_ok_iff.mp hw1
              change w'.val = w.val + 1 at this
              simp only [List.length_cons] at hlen
              change w'.val + xs'.length = input.val.length
              omega
        · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨w1, hw1, hb⟩ := bind_ok_iff.mp hb
          split at hb
          · cases hb
          · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
            cases hb
            have := UScalar.add_eq_ok_iff.mp hw1
            change w'.val = w.val + 1 at this
            simp only [List.length_cons] at hlen
            change w'.val + xs'.length = input.val.length
            omega
    · rintro ⟨⟨xs⟩, w, p, v⟩ res hlen hb w' v' heq
      unfold wire.varint_loop.body at hb
      cases xs with
      | nil =>
        simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok] at hb
        cases hb; cases heq
      | cons b bs =>
        simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
        split at hb
        · split at hb
          · cases hb; cases heq
          · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
            obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
            obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
            obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
            obtain ⟨w1, hw1, hb⟩ := bind_ok_iff.mp hb
            split at hb
            · cases hb; cases heq
              have := UScalar.add_eq_ok_iff.mp hw1
              change w'.val = w.val + 1 at this
              simp only [List.length_cons] at hlen
              omega
            · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
              cases hb
        · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨w1, hw1, hb⟩ := bind_ok_iff.mp hb
          split at hb
          · cases hb; cases heq
            have := UScalar.add_eq_ok_iff.mp hw1
            change w'.val = w.val + 1 at this
            simp only [List.length_cons] at hlen
            omega
          · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
            cases hb
  exact all (.Ok (width, val)) h width val rfl

theorem varint_width_pos {input : Slice Std.U8} {width : Std.Usize} {val : Std.U64}
    (h : wire.varint input = .ok (.Ok (width, val))) :
    1 ≤ width.val := (varint_width_bounds h).1

theorem tag_head_bounds {input : Slice Std.U8} {head : Std.Usize} {tag : Std.U64}
    (h : wire.tag input = .ok (.Ok (head, tag))) :
    1 ≤ head.val ∧ head.val ≤ input.val.length := by
  unfold wire.tag at h
  obtain ⟨r, hr, h⟩ := bind_ok_iff.mp h
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok p =>
    rcases p with ⟨h0, t0⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    split at h
    · cases h
    · split at h
      · cases h
      · obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
        split at h
        · cases h
        · have hpair := core.result.Result.Ok.inj (Result.ok.inj h)
          have : h0 = head := congrArg Prod.fst hpair
          subst this
          exact varint_width_bounds hr

theorem length_head_bounds {input : Slice Std.U8} {n size : Std.Usize}
    (h : wire.length input = .ok (.Ok (n, size))) :
    1 ≤ n.val ∧ n.val ≤ input.val.length ∧ size.val ≤ input.val.length - n.val := by
  unfold wire.length at h
  obtain ⟨r, hr, h⟩ := bind_ok_iff.mp h
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok p =>
    rcases p with ⟨n0, s0⟩
    have hn := varint_width_bounds hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨i1, hi1, h⟩ := bind_ok_iff.mp h
    obtain ⟨i2, hi2, h⟩ := bind_ok_iff.mp h
    split at h
    · cases h
    · rename_i hle
      obtain ⟨s1, hs1, h⟩ := bind_ok_iff.mp h
      have hpair := core.result.Result.Ok.inj (Result.ok.inj h)
      have hn_eq : n0 = n := congrArg Prod.fst hpair
      have hs_eq : s1 = size := congrArg Prod.snd hpair
      subst hn_eq; subst hs_eq
      have hi1v : i1.val + n0.val = input.val.length := UScalar.sub_eq_ok_iff.mp hi1
      have hi2v : i2.val = i1.val := by
        have hcast := congrArg UScalar.val (Result.ok.inj hi2)
        have : i1.val < UScalarTy.U64.size := by
          have := i1.bound; rw [show UScalarTy.Usize.size = UScalarTy.U64.size from rfl] at this; exact this
        rw [UScalar.cast] at hcast
        simpa [UScalar.wrap, Nat.mod_eq_of_lt this] using hcast.symm
      have hs1v : s1.val = s0.val := by
        have hcast := congrArg UScalar.val (Result.ok.inj hs1)
        have : s0.val < UScalarTy.Usize.size := by
          have := s0.bound; rw [show UScalarTy.U64.size = UScalarTy.Usize.size from rfl] at this; exact this
        rw [UScalar.cast] at hcast
        simpa [UScalar.wrap, Nat.mod_eq_of_lt this] using hcast.symm
      change ¬ s0.val > i2.val at hle
      omega

theorem split_at_len_snd {α : Type} {s a b : Slice α} {idx : Std.Usize}
    (h : core.slice.Slice.split_at s idx = .ok (a, b)) :
    a.val.length = idx.val ∧ idx.val ≤ s.val.length ∧ b.val.length = s.val.length - idx.val := by
  unfold core.slice.Slice.split_at at h
  split at h
  · cases h
    rename_i hle
    have hidx : idx.val ≤ s.val.length := hle
    exact ⟨by simp [List.length_take, hidx], hidx, by simp [List.length_drop]⟩
  · cases h

theorem to_vec_u8_len {s : Slice Std.U8} {v : alloc.vec.Vec Std.U8}
    (h : alloc.slice.Slice.to_vec core.clone.CloneU8 s = .ok v) :
    v.val = s.val := by
  have self : alloc.slice.Slice.to_vec core.clone.CloneU8 s = .ok s :=
    alloc.slice.Slice.to_vec_eq_self_iff.mpr (fun _ _ => rfl)
  rw [self] at h
  exact congrArg Slice.val (Result.ok.inj h).symm

theorem wire_fixed_le {input : Slice Std.U8} {w : Std.Usize} {val : Std.U64}
    (h : wire.fixed input w = .ok (.Ok val)) : w.val ≤ input.val.length := by
  unfold wire.fixed at h
  by_cases hgt : w > Slice.len input
  · simp only [hgt, ite_true] at h; cases h
  · change ¬ w.val > input.val.length at hgt; omega

theorem wire_field_cost_and_width {input : Slice Std.U8} {width : Std.Usize} {f : wire.Field}
    (h : wire.field input = .ok (.Ok (width, f))) :
    fieldCost f ≤ width.val ∧ width.val ≤ input.val.length := by
  unfold wire.field at h
  obtain ⟨rt, hrt, h⟩ := bind_ok_iff.mp h
  cases rt with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok p =>
    rcases p with ⟨head, tag⟩
    have hhead := tag_head_bounds hrt
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨number, _, h⟩ := bind_ok_iff.mp h
    obtain ⟨number, _, h⟩ := bind_ok_iff.mp h
    obtain ⟨p_split, hsplit, h⟩ := bind_ok_iff.mp h
    have hrest : p_split.2.val.length = input.val.length - head.val := (split_at_len_snd hsplit).2.2
    let rest := p_split.2
    obtain ⟨wireTy, _, h⟩ := bind_ok_iff.mp h
    cases wireTy with
    | mk wv wb =>
      match wv with
      | 0 =>
        obtain ⟨rv, hrv, h⟩ := bind_ok_iff.mp h
        cases rv with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
        | Ok val1 =>
          rcases val1 with ⟨n, value⟩
          have hn := varint_width_bounds hrv
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          obtain ⟨i2, hi2, h⟩ := bind_ok_iff.mp h
          have hpair := core.result.Result.Ok.inj (Result.ok.inj h)
          have hw_eq : i2 = width := congrArg Prod.fst hpair
          have hf_eq : ({ number, value := wire.Value.Varint value } : wire.Field) = f :=
            congrArg Prod.snd hpair
          subst hw_eq; subst hf_eq
          have hw : i2.val = head.val + n.val := UScalar.add_eq_ok_iff.mp hi2
          have hhead_le := hhead.2
          have hn_le := hn.2
          have hn_pos := hn.1
          have hrest_le : rest.val.length ≤ input.val.length - head.val := Nat.le_of_eq hrest
          simp only [fieldCost]
          exact ⟨by omega, by omega⟩
      | 1 =>
        obtain ⟨rv, hrv, h⟩ := bind_ok_iff.mp h
        cases rv with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
        | Ok val1 =>
          have h8 : 8 ≤ rest.val.length := wire_fixed_le hrv
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          obtain ⟨i2, hi2, h⟩ := bind_ok_iff.mp h
          cases h
          have hw := UScalar.add_eq_ok_iff.mp hi2
          change width.val = head.val + 8 at hw
          have hrest_le : rest.val.length ≤ input.val.length - head.val := Nat.le_of_eq hrest
          simp [fieldCost]; exact ⟨by omega, by omega⟩
      | 2 =>
        obtain ⟨rl, hrl, h⟩ := bind_ok_iff.mp h
        cases rl with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
        | Ok val1 =>
          rcases val1 with ⟨n, size⟩
          have hn := length_head_bounds hrl
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          obtain ⟨p_sb, hsb, h⟩ := bind_ok_iff.mp h
          have hbody : p_sb.2.val.length = rest.val.length - n.val := (split_at_len_snd hsb).2.2
          let body := p_sb.2
          obtain ⟨p_sb2, hsb2, h⟩ := bind_ok_iff.mp h
          have hb_len : p_sb2.1.val.length = size.val := (split_at_len_snd hsb2).1
          have hsz : size.val ≤ body.val.length := (split_at_len_snd hsb2).2.1
          let bytes := p_sb2.1
          obtain ⟨w0, hw0, h⟩ := bind_ok_iff.mp h
          obtain ⟨v, hv, h⟩ := bind_ok_iff.mp h
          obtain ⟨i3, hi3, h⟩ := bind_ok_iff.mp h
          have hpair := core.result.Result.Ok.inj (Result.ok.inj h)
          have hw_eq : i3 = width := congrArg Prod.fst hpair
          have hf_eq : ({ number, value := wire.Value.Bytes v } : wire.Field) = f :=
            congrArg Prod.snd hpair
          subst hw_eq; subst hf_eq
          have hveq : v.val = bytes.val := to_vec_u8_len hv
          have hw0eq : w0.val = n.val + bytes.val.length := UScalar.add_eq_ok_iff.mp hw0
          have hi3eq : i3.val = head.val + w0.val := UScalar.add_eq_ok_iff.mp hi3
          have hhead_le := hhead.2
          have hn_pos := hn.1
          have hn_le := hn.2.1
          have hsz_le := hn.2.2
          have hrest_le : rest.val.length ≤ input.val.length - head.val := Nat.le_of_eq hrest
          have hbody_le : body.val.length ≤ rest.val.length - n.val := Nat.le_of_eq hbody
          have hbytes_le : bytes.val.length ≤ body.val.length := by rw [hb_len]; exact hsz
          simp only [fieldCost, hveq]
          exact ⟨by omega, by omega⟩
      | 3 =>
        obtain ⟨i2, hi2, h⟩ := bind_ok_iff.mp h
        cases h
        have hw := UScalar.add_eq_ok_iff.mp hi2
        change width.val = head.val + 0 at hw
        simp [fieldCost]; omega
      | 4 =>
        obtain ⟨i2, hi2, h⟩ := bind_ok_iff.mp h
        cases h
        have hw := UScalar.add_eq_ok_iff.mp hi2
        change width.val = head.val + 0 at hw
        simp [fieldCost]; omega
      | 5 =>
        obtain ⟨rv, hrv, h⟩ := bind_ok_iff.mp h
        cases rv with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
        | Ok val1 =>
          have h4 : 4 ≤ rest.val.length := wire_fixed_le hrv
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          obtain ⟨number, _, h⟩ := bind_ok_iff.mp h
          obtain ⟨i3, hi3, h⟩ := bind_ok_iff.mp h
          cases h
          have hw := UScalar.add_eq_ok_iff.mp hi3
          change width.val = head.val + 4 at hw
          have hrest_le : rest.val.length ≤ input.val.length - head.val := Nat.le_of_eq hrest
          simp [fieldCost]; exact ⟨by omega, by omega⟩
      | _ + 6 => cases h

theorem wire_decode_bound {input : Slice Std.U8} {frame : wire.Frame}
    {fields : alloc.vec.Vec wire.Field}
    (h : wire.decode input frame = .ok (.Ok fields)) :
    input.val.length ≤ (match frame with | .Descriptor => 16777216 | .Message => 4194304) ∧
      allCost fields.val ≤ input.val.length := by
  unfold wire.decode at h
  have ⟨limit, hlim, h⟩ : ∃ limit : Std.Usize,
      (match frame with
        | wire.Frame.Descriptor => Result.ok (⟨16777216, by decide⟩ : Std.Usize)
        | wire.Frame.Message => Result.ok (⟨4194304, by decide⟩ : Std.Usize)) = .ok limit ∧
      (if Slice.len input > limit then Result.ok (core.result.Result.Err wire.Error.TooLarge)
       else wire.decode_loop input frame (⟨0, by decide⟩ : Std.Usize)
         (alloc.vec.Vec.new wire.Field) (alloc.vec.Vec.new Std.U32)) = .ok (.Ok fields) := by
    cases frame <;> exact ⟨_, rfl, h⟩
  split at h
  · cases h
  · rename_i hle
    have hinput : input.val.length ≤ match frame with | .Descriptor => 16777216 | .Message => 4194304 := by
      cases frame with
      | Descriptor =>
        have hlv : limit.val = 16777216 := congrArg UScalar.val (Result.ok.inj hlim).symm
        change ¬ input.val.length > limit.val at hle
        dsimp only; omega
      | Message =>
        have hlv : limit.val = 4194304 := congrArg UScalar.val (Result.ok.inj hlim).symm
        change ¬ input.val.length > limit.val at hle
        dsimp only; omega
    have hcost : allCost fields.val ≤ input.val.length := by
      unfold wire.decode_loop at h
      have all : ∀ (r : core.result.Result (alloc.vec.Vec wire.Field) wire.Error),
          loop (fun (fr, off, fs, gr) => wire.decode_loop.body input fr off fs gr)
            (frame, (⟨0, by decide⟩ : Std.Usize), alloc.vec.Vec.new wire.Field,
             alloc.vec.Vec.new Std.U32) = .ok r →
          ∀ out, r = .Ok out → allCost out.val ≤ input.val.length := by
        intro r hr
        refine loop_invariant
          (body := fun (fr, off, fs, gr) => wire.decode_loop.body input fr off fs gr)
          (I := fun s => allCost s.2.2.1.val ≤ s.2.1.val ∧ s.2.1.val ≤ input.val.length)
          (Q := fun r => ∀ out, r = .Ok out → allCost out.val ≤ input.val.length)
          ?_ ?_ ⟨by simp [allCost, alloc.vec.Vec.new], Nat.zero_le _⟩ hr
        · rintro ⟨fr, off, fs, gr⟩ ⟨fr', off', fs', gr'⟩ ⟨hcost, hoff⟩ hb
          unfold wire.decode_loop.body at hb
          simp only at hb
          split at hb
          · rename_i hlt
            obtain ⟨p_sp, hsplit, hb⟩ := bind_ok_iff.mp hb
            have hrest : p_sp.2.val.length = input.val.length - off.val := (split_at_len_snd hsplit).2.2
            let rest := p_sp.2
            obtain ⟨rf, hrf, hb⟩ := bind_ok_iff.mp hb
            cases rf with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
            | Ok val =>
              rcases val with ⟨width, next⟩
              have hw := wire_field_cost_and_width hrf
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
              have step_ok : ∀ {off1 fs1 gr1 fr1},
                  off + width = Result.ok off1 → alloc.vec.Vec.push fs next = Result.ok fs1 →
                  (Result.ok (ControlFlow.cont (fr1, off1, fs1, gr1)) :
                    Result (ControlFlow (wire.Frame × Std.Usize × alloc.vec.Vec wire.Field × alloc.vec.Vec Std.U32)
                      (core.result.Result (alloc.vec.Vec wire.Field) wire.Error))) =
                    .ok (.cont (fr', off', fs', gr')) →
                  allCost fs'.val ≤ off'.val ∧ off'.val ≤ input.val.length := by
                intro off1 fs1 gr1 fr1 hoff1 hfs1 hres
                have htuple := ControlFlow.cont.inj (Result.ok.inj hres)
                have ho_eq : off1 = off' := congrArg (fun x => x.2.1) htuple
                have hf_eq : fs1 = fs' := congrArg (fun x => x.2.2.1) htuple
                subst ho_eq; subst hf_eq
                have ho : off1.val = off.val + width.val := UScalar.add_eq_ok_iff.mp hoff1
                have hf := alloc.vec.Vec.push_eq_ok_iff.mp hfs1
                have hrest_le : rest.val.length ≤ input.val.length - off.val := Nat.le_of_eq hrest
                have hw1 : fieldCost next ≤ width.val := hw.1
                have hw2 : width.val ≤ rest.val.length := hw.2
                constructor
                · rw [hf, allCost_append, allCost_cons, allCost_nil]
                  exact Nat.le_trans (Nat.add_le_add hcost (by simpa [allCost] using hw1))
                    (Nat.le_of_eq ho.symm)
                · rw [ho]
                  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hw2 hrest_le) _)
                    (Nat.le_of_eq (Nat.add_sub_cancel' hoff))
              cases hnv : next.value with
              | Varint _ | Fixed64 _ | Bytes _ | Fixed32 _ =>
                simp only [hnv] at hb
                obtain ⟨off1, hoff1, hb⟩ := bind_ok_iff.mp hb
                obtain ⟨fs1, hfs1, hb⟩ := bind_ok_iff.mp hb
                exact step_ok hoff1 hfs1 hb
              | Start =>
                simp only [hnv] at hb
                cases fr with
                | Descriptor => cases hb
                | Message =>
                  obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                  obtain ⟨off1, hoff1, hb⟩ := bind_ok_iff.mp hb
                  obtain ⟨fs1, hfs1, hb⟩ := bind_ok_iff.mp hb
                  exact step_ok hoff1 hfs1 hb
              | End =>
                simp only [hnv] at hb
                obtain ⟨p_pop, _, hb⟩ := bind_ok_iff.mp hb
                cases ho : p_pop.1 with
                | none => simp only [ho] at hb; cases hb
                | some open_ =>
                  simp only [ho] at hb
                  split at hb
                  · obtain ⟨off1, hoff1, hb⟩ := bind_ok_iff.mp hb
                    obtain ⟨fs1, hfs1, hb⟩ := bind_ok_iff.mp hb
                    exact step_ok hoff1 hfs1 hb
                  · cases hb
          · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
            split at hb <;> cases hb
        · rintro ⟨fr, off, fs, gr⟩ res ⟨hcost, hoff⟩ hb out heq
          unfold wire.decode_loop.body at hb
          simp only at hb
          split at hb
          · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
            obtain ⟨rf, _, hb⟩ := bind_ok_iff.mp hb
            cases rf with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
              cases hb; cases heq
            | Ok val =>
              rcases val with ⟨_, next⟩
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
              cases hnv : next.value with
              | Varint _ | Fixed64 _ | Bytes _ | Fixed32 _ =>
                simp only [hnv] at hb
                obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                cases hb
              | Start =>
                simp only [hnv] at hb
                cases fr with
                | Descriptor => cases hb; cases heq
                | Message =>
                  obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                  obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                  obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                  cases hb
              | End =>
                simp only [hnv] at hb
                obtain ⟨p_pop, _, hb⟩ := bind_ok_iff.mp hb
                cases ho : p_pop.1 with
                | none => simp only [ho] at hb; cases hb; cases heq
                | some _ =>
                  simp only [ho] at hb
                  split at hb
                  · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                    obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                    cases hb
                  · cases hb; cases heq
          · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
            split at hb
            · have hdone := ControlFlow.done.inj (Result.ok.inj hb)
              have : fs = out := core.result.Result.Ok.inj (hdone.trans heq)
              subst this; exact Nat.le_trans hcost hoff
            · cases hb; cases heq
      exact all (.Ok fields) h fields rfl
    exact ⟨by cases frame <;> exact hinput, hcost⟩

theorem record_parse_bound {input : Slice Std.U8} {r : descriptor.record.Record}
    (h : descriptor.record.Record.parse input = .ok (.Ok r)) :
    input.val.length ≤ 16777216 ∧ allCost r.fields.val ≤ input.val.length := by
  unfold descriptor.record.Record.parse at h
  obtain ⟨res, hres, h⟩ := bind_ok_iff.mp h
  cases res with
  | Err e => cases e <;> cases h
  | Ok fs =>
    cases h
    exact wire_decode_bound hres

#print axioms record_parse_bound

/-! ### Field-number partitioned cost and schema message/field count bounds -/

def fieldCostAt (num : Std.U32) (f : wire.Field) : Nat :=
  if f.number = num then fieldCost f else 0

def allCostAt (num : Std.U32) (fs : List wire.Field) : Nat :=
  (fs.map (fieldCostAt num)).sum

theorem allCostAt_nil (num : Std.U32) : allCostAt num [] = 0 := rfl

theorem allCostAt_cons (num : Std.U32) (f : wire.Field) (fs : List wire.Field) :
    allCostAt num (f :: fs) = fieldCostAt num f + allCostAt num fs := rfl

theorem allCostAt_le_allCost (num : Std.U32) (fs : List wire.Field) :
    allCostAt num fs ≤ allCost fs := by
  induction fs with
  | nil => simp [allCostAt, allCost]
  | cons f fs ih =>
    rw [allCostAt_cons, allCost_cons]
    unfold fieldCostAt
    split <;> omega

theorem allCostAt_disjoint_add {a b : Std.U32} (hne : a ≠ b) (fs : List wire.Field) :
    allCostAt a fs + allCostAt b fs ≤ allCost fs := by
  induction fs with
  | nil => simp [allCostAt, allCost]
  | cons f fs ih =>
    rw [allCostAt_cons, allCostAt_cons, allCost_cons]
    unfold fieldCostAt
    by_cases ha : f.number = a
    · have hb : f.number ≠ b := fun h => hne (ha.symm.trans h)
      rw [if_pos ha, if_neg hb]; omega
    · by_cases hb : f.number = b
      · rw [if_neg ha, if_pos hb]; omega
      · rw [if_neg ha, if_neg hb]; omega

theorem field_payload_true {field : wire.Field} {num : Std.U32}
    (h : descriptor.record.Field.payload field num = .ok true) :
    field.number = num ∧ ∃ b, field.value = .Bytes b := by
  unfold descriptor.record.Field.payload at h
  split at h
  · rename_i heq
    cases hv : field.value with
    | Bytes b => exact ⟨heq, b, rfl⟩
    | Varint _ | Fixed64 _ | Start | End | Fixed32 _ => simp [hv] at h
  · cases h

theorem record_bytes_eq {field : wire.Field} {b : Slice Std.U8}
    (h : descriptor.record.bytes field = .ok (.Ok b)) :
    ∃ v : alloc.vec.Vec Std.U8, field.value = .Bytes v ∧ v = b := by
  unfold descriptor.record.bytes at h
  cases hv : field.value with
  | Bytes v =>
    simp only [hv, alloc.vec.Vec.deref_eq] at h
    exact ⟨v, rfl, core.result.Result.Ok.inj (Result.ok.inj h)⟩
  | Varint _ | Fixed64 _ | Start | End | Fixed32 _ => simp [hv] at h

theorem record_messages_count {self : descriptor.record.Record} {num : Std.U32}
    {out : alloc.vec.Vec descriptor.record.Record}
    (h : descriptor.record.Record.messages self num = .ok (.Ok out)) :
    out.val.length ≤ allCostAt num self.fields.val := by
  unfold descriptor.record.Record.messages descriptor.record.Record.messages_loop at h
  simp only [alloc.vec.Vec.deref_eq, core.slice.Slice.iter, bind_ok] at h
  have all : ∀ (r : core.result.Result (alloc.vec.Vec descriptor.record.Record) descriptor.RegistrationError),
      loop (fun (iter1, records1) => descriptor.record.Record.messages_loop.body num iter1 records1)
        (⟨self.fields.val⟩, alloc.vec.Vec.new descriptor.record.Record) = .ok r →
      ∀ ms, r = .Ok ms → ms.val.length ≤ allCostAt num self.fields.val := by
    intro r hr
    refine loop_invariant
      (body := fun (iter1, records1) => descriptor.record.Record.messages_loop.body num iter1 records1)
      (I := fun s => s.2.val.length + allCostAt num s.1.remaining ≤ allCostAt num self.fields.val)
      (Q := fun r => ∀ ms, r = .Ok ms → ms.val.length ≤ allCostAt num self.fields.val)
      ?_ ?_ (by simp [alloc.vec.Vec.new]) hr
    · rintro ⟨⟨xs⟩, recs⟩ ⟨⟨xs'⟩, recs'⟩ hinv hb
      unfold descriptor.record.Record.messages_loop.body at hb
      cases xs with
      | nil => simp [core.slice.iter.IteratorSliceIter.next_nil] at hb
      | cons f fs =>
        simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
        obtain ⟨b, hb_pay, hb⟩ := bind_ok_iff.mp hb
        cases b with
        | false =>
          have htuple := ControlFlow.cont.inj (Result.ok.inj hb)
          have hx_eq : ({ remaining := fs } : core.slice.iter.Iter wire.Field) = ⟨xs'⟩ :=
            congrArg Prod.fst htuple
          have hr_eq : recs = recs' := congrArg Prod.snd htuple
          cases hx_eq; subst hr_eq
          simp only [allCostAt_cons] at hinv
          change recs.val.length + allCostAt num xs' ≤ allCostAt num self.fields.val
          omega
        | true =>
          have ⟨hnum, _, _⟩ := field_payload_true hb_pay
          obtain ⟨rb, hrb, hb⟩ := bind_ok_iff.mp hb
          cases rb with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hb
          | Ok bs =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨rr, _, hb⟩ := bind_ok_iff.mp hb
            cases rr with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
            | Ok val =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
              obtain ⟨recs1, hpush, hb⟩ := bind_ok_iff.mp hb
              have htuple := ControlFlow.cont.inj (Result.ok.inj hb)
              have hx_eq : ({ remaining := fs } : core.slice.iter.Iter wire.Field) = ⟨xs'⟩ :=
                congrArg Prod.fst htuple
              have hr_eq : recs1 = recs' := congrArg Prod.snd htuple
              cases hx_eq; subst hr_eq
              have hp : recs1.val = recs.val ++ [val] := alloc.vec.Vec.push_eq_ok_iff.mp hpush
              have hfc : 1 ≤ fieldCostAt num f := by
                simp only [fieldCostAt, hnum, ite_true]
                have := fieldCost_ge_one_plus_bytes f; omega
              simp only [allCostAt_cons] at hinv
              change recs1.val.length + allCostAt num xs' ≤ allCostAt num self.fields.val
              rw [hp, List.length_append, List.length_singleton]
              omega
    · rintro ⟨⟨xs⟩, recs⟩ res hinv hb ms heq
      unfold descriptor.record.Record.messages_loop.body at hb
      cases xs with
      | nil =>
        simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok] at hb
        have hdone := ControlFlow.done.inj (Result.ok.inj hb)
        have : recs = ms := core.result.Result.Ok.inj (hdone.trans heq)
        subst this
        simp only [allCostAt_nil, Nat.add_zero] at hinv
        exact hinv
      | cons f fs =>
        simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
        obtain ⟨b, _, hb⟩ := bind_ok_iff.mp hb
        cases b with
        | false => cases hb
        | true =>
          obtain ⟨rb, _, hb⟩ := bind_ok_iff.mp hb
          cases rb with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hb
            cases hb; cases heq
          | Ok bs =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨rr, _, hb⟩ := bind_ok_iff.mp hb
            cases rr with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
              cases hb; cases heq
            | Ok val =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
              obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
              cases hb
  exact all (.Ok out) h out rfl

theorem columns_length_le {record : descriptor.record.Record}
    {features : descriptor.schema.fields.Features} {proto3 : Bool}
    {cols : alloc.vec.Vec descriptor.schema.Column}
    (h : descriptor.schema.fields.columns record features proto3 = .ok (.Ok cols)) :
    cols.val.length ≤ allCostAt (⟨2, by decide⟩ : Std.U32) record.fields.val := by
  unfold descriptor.schema.fields.columns at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  split at h
  · cases h
  · obtain ⟨ro, _, h⟩ := bind_ok_iff.mp h
    cases ro with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok oneofs =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨rm, hrm, h⟩ := bind_ok_iff.mp h
      cases rm with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
      | Ok decls =>
        have hdecls : decls.val.length ≤ allCostAt (⟨2, by decide⟩ : Std.U32) record.fields.val :=
          record_messages_count hrm
        simp only [core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.Vec.deref_eq,
          core.slice.Slice.iter, bind_ok] at h
        unfold descriptor.schema.fields.columns_loop at h
        have hcols : cols.val.length ≤ decls.val.length := by
          refine loop_invariant
            (body := fun (iter1, cs) =>
              descriptor.schema.fields.columns_loop.body features proto3 oneofs decls iter1 cs)
            (I := fun s => s.2.val.length + s.1.remaining.length ≤ decls.val.length)
            (Q := fun r => ∀ cs, r = .Ok cs → cs.val.length ≤ decls.val.length)
            ?_ ?_ (by simp [alloc.vec.Vec.new]) h cols rfl
          · rintro ⟨⟨xs⟩, cs⟩ ⟨⟨xs'⟩, cs'⟩ hinv hb
            unfold descriptor.schema.fields.columns_loop.body at hb
            cases xs with
            | nil => simp [core.slice.iter.IteratorSliceIter.next_nil] at hb
            | cons r rs =>
              simp only [core.slice.iter.IteratorSliceIter.next_cons, alloc.vec.Vec.deref_eq,
                bind_ok] at hb
              obtain ⟨rc, _, hb⟩ := bind_ok_iff.mp hb
              cases rc with
              | Err _ =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at hb
              | Ok val =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
                obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                split at hb
                · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                  obtain ⟨rsyn, _, hb⟩ := bind_ok_iff.mp hb
                  cases rsyn with
                  | Err _ =>
                    simp [core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame] at hb
                  | Ok _ =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
                    obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                    split at hb
                    · cases hb
                    · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                      split at hb
                      · cases hb
                      · obtain ⟨cs1, hpush, hb⟩ := bind_ok_iff.mp hb
                        have ht := ControlFlow.cont.inj (Result.ok.inj hb)
                        have hx : ({ remaining := rs } : core.slice.iter.Iter descriptor.record.Record) = ⟨xs'⟩ :=
                          congrArg Prod.fst ht
                        have hc : cs1 = cs' := congrArg Prod.snd ht
                        cases hx; subst hc
                        have hp := alloc.vec.Vec.push_eq_ok_iff.mp hpush
                        simp only [List.length_cons] at hinv
                        change cs1.val.length + xs'.length ≤ decls.val.length
                        rw [hp, List.length_append, List.length_singleton]; omega
                · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                  split at hb
                  · cases hb
                  · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                    split at hb
                    · cases hb
                    · obtain ⟨cs1, hpush, hb⟩ := bind_ok_iff.mp hb
                      have ht := ControlFlow.cont.inj (Result.ok.inj hb)
                      have hx : ({ remaining := rs } : core.slice.iter.Iter descriptor.record.Record) = ⟨xs'⟩ :=
                        congrArg Prod.fst ht
                      have hc : cs1 = cs' := congrArg Prod.snd ht
                      cases hx; subst hc
                      have hp := alloc.vec.Vec.push_eq_ok_iff.mp hpush
                      simp only [List.length_cons] at hinv
                      change cs1.val.length + xs'.length ≤ decls.val.length
                      rw [hp, List.length_append, List.length_singleton]; omega
          · rintro ⟨⟨xs⟩, cs⟩ res hinv hb out heq
            unfold descriptor.schema.fields.columns_loop.body at hb
            cases xs with
            | nil =>
              simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok] at hb
              have hdone := ControlFlow.done.inj (Result.ok.inj hb)
              have : cs = out := core.result.Result.Ok.inj (hdone.trans heq)
              subst this; simpa using hinv
            | cons r rs =>
              simp only [core.slice.iter.IteratorSliceIter.next_cons, alloc.vec.Vec.deref_eq,
                bind_ok] at hb
              obtain ⟨rc, _, hb⟩ := bind_ok_iff.mp hb
              cases rc with
              | Err _ =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at hb
                cases hb; cases heq
              | Ok _ =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
                obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                split at hb
                · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                  obtain ⟨rsyn, _, hb⟩ := bind_ok_iff.mp hb
                  cases rsyn with
                  | Err _ =>
                    simp [core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame] at hb
                    cases hb; cases heq
                  | Ok _ =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
                    obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                    split at hb
                    · cases hb; cases heq
                    · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                      split at hb
                      · cases hb; cases heq
                      · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb; cases hb
                · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                  split at hb
                  · cases hb; cases heq
                  · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                    split at hb
                    · cases hb; cases heq
                    · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb; cases hb
        exact Nat.le_trans hcols hdecls

def declBudget (d : descriptor.schema.fields.Declaration) : Nat :=
  1 + allCost d.record.fields.val

def levelBudget (level : List descriptor.schema.fields.Declaration) : Nat :=
  (level.map declBudget).sum

theorem levelBudget_nil : levelBudget [] = 0 := rfl
theorem levelBudget_cons (d : descriptor.schema.fields.Declaration)
    (ds : List descriptor.schema.fields.Declaration) :
    levelBudget (d :: ds) = declBudget d + levelBudget ds := rfl
theorem levelBudget_append (a b : List descriptor.schema.fields.Declaration) :
    levelBudget (a ++ b) = levelBudget a + levelBudget b := by
  simp [levelBudget, List.map_append, List.sum_append]

theorem enqueue_budget_le
    {next next' : alloc.vec.Vec descriptor.schema.fields.Declaration}
    {parent : name.Text} {features : descriptor.schema.fields.Features}
    {record : descriptor.record.Record} {num : Std.U32}
    (h : descriptor.schema.fields.enqueue next parent features record num = .ok (.Ok (), next')) :
    levelBudget next'.val ≤ levelBudget next.val + allCostAt num record.fields.val := by
  unfold descriptor.schema.fields.enqueue descriptor.schema.fields.enqueue_loop at h
  simp only [alloc.vec.Vec.deref_eq, core.slice.Slice.iter, bind_ok] at h
  have all : ∀ (r : core.result.Result Unit descriptor.RegistrationError ×
      alloc.vec.Vec descriptor.schema.fields.Declaration),
      loop (fun (iter1, next1) =>
        descriptor.schema.fields.enqueue_loop.body parent features num iter1 next1)
        (⟨record.fields.val⟩, next) = .ok r →
      r.1 = .Ok () →
      levelBudget r.2.val ≤ levelBudget next.val + allCostAt num record.fields.val := by
    intro r hr
    refine loop_invariant
      (body := fun (iter1, next1) =>
        descriptor.schema.fields.enqueue_loop.body parent features num iter1 next1)
      (I := fun s => levelBudget s.2.val + allCostAt num s.1.remaining ≤
        levelBudget next.val + allCostAt num record.fields.val)
      (Q := fun r => r.1 = .Ok () →
        levelBudget r.2.val ≤ levelBudget next.val + allCostAt num record.fields.val)
      ?_ ?_ (Nat.le_refl _) hr
    · rintro ⟨⟨xs⟩, q⟩ ⟨⟨xs'⟩, q'⟩ hinv hb
      unfold descriptor.schema.fields.enqueue_loop.body at hb
      cases xs with
      | nil => simp [core.slice.iter.IteratorSliceIter.next_nil] at hb
      | cons f fs =>
        simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
        obtain ⟨b, hb_pay, hb⟩ := bind_ok_iff.mp hb
        cases b with
        | false =>
          have ht := ControlFlow.cont.inj (Result.ok.inj hb)
          have hx : ({ remaining := fs } : core.slice.iter.Iter wire.Field) = ⟨xs'⟩ :=
            congrArg Prod.fst ht
          have hq : q = q' := congrArg Prod.snd ht
          cases hx; subst hq
          simp only [allCostAt_cons] at hinv
          change levelBudget q.val + allCostAt num xs' ≤ _
          omega
        | true =>
          have ⟨hnum, _, _⟩ := field_payload_true hb_pay
          obtain ⟨t, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨rb, hrb, hb⟩ := bind_ok_iff.mp hb
          cases rb with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hb
          | Ok bs =>
            have ⟨v, hfv, hvb⟩ := record_bytes_eq hrb
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨rr, hrr, hb⟩ := bind_ok_iff.mp hb
            cases rr with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
            | Ok child =>
              have hchild := (record_parse_bound hrr).2
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
              obtain ⟨q1, hpush, hb⟩ := bind_ok_iff.mp hb
              have ht := ControlFlow.cont.inj (Result.ok.inj hb)
              have hx : ({ remaining := fs } : core.slice.iter.Iter wire.Field) = ⟨xs'⟩ :=
                congrArg Prod.fst ht
              have hq : q1 = q' := congrArg Prod.snd ht
              cases hx; subst hq
              have hp := alloc.vec.Vec.push_eq_ok_iff.mp hpush
              have hfc : declBudget ⟨t, features, child⟩ ≤ fieldCostAt num f := by
                simp only [declBudget, fieldCostAt, hnum, ite_true, fieldCost, hfv, hvb]
                omega
              simp only [allCostAt_cons] at hinv
              change levelBudget q1.val + allCostAt num xs' ≤ _
              rw [hp, levelBudget_append, levelBudget_cons, levelBudget_nil]
              omega
    · rintro ⟨⟨xs⟩, q⟩ res hinv hb heq
      unfold descriptor.schema.fields.enqueue_loop.body at hb
      cases xs with
      | nil =>
        simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok] at hb
        have hdone := ControlFlow.done.inj (Result.ok.inj hb)
        have hq : q = res.2 := congrArg Prod.snd hdone
        rw [← hq]
        simp only [allCostAt_nil, Nat.add_zero] at hinv
        exact hinv
      | cons f fs =>
        simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
        obtain ⟨b, _, hb⟩ := bind_ok_iff.mp hb
        cases b with
        | false => cases hb
        | true =>
          obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨rb, _, hb⟩ := bind_ok_iff.mp hb
          cases rb with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hb
            cases hb; cases heq
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨rr, _, hb⟩ := bind_ok_iff.mp hb
            cases rr with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
              cases hb; cases heq
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
              obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
              cases hb
  exact all (.Ok (), next') h rfl

def schemaFields (s : descriptor.schema.Schema) : Nat :=
  (s.messages.val.map (fun m => m.fields.val.length)).sum

def schemaBudget (s : descriptor.schema.Schema) : Nat :=
  s.messages.val.length + schemaFields s

theorem read_enums_messages
    {self self' : descriptor.schema.Schema} {parent : name.Text}
    {record : descriptor.record.Record} {num : Std.U32}
    {base : descriptor.schema.fields.Features}
    {res : core.result.Result Unit descriptor.RegistrationError}
    (h : descriptor.schema.fields.Schema.read_enums self parent record num base = .ok (res, self')) :
    self'.messages = self.messages := by
  unfold descriptor.schema.fields.Schema.read_enums at h
  obtain ⟨rm, _, h⟩ := bind_ok_iff.mp h
  cases rm with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
    cases h.2; rfl
  | Ok decls =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.Vec.deref_eq,
      core.slice.Slice.iter, bind_ok] at h
    unfold descriptor.schema.fields.Schema.read_enums_loop at h
    exact loop_invariant
      (body := fun (it, sc) =>
        descriptor.schema.fields.Schema.read_enums_loop.body parent base it sc)
      (I := fun s => s.2.messages = self.messages)
      (Q := fun p => p.2.messages = self.messages)
      (by
        rintro ⟨⟨xs⟩, sc⟩ ⟨⟨xs'⟩, sc'⟩ hinv hb
        unfold descriptor.schema.fields.Schema.read_enums_loop.body at hb
        cases xs with
        | nil => simp [core.slice.iter.IteratorSliceIter.next_nil] at hb
        | cons r rs =>
          simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
          obtain ⟨r1, _, hb⟩ := bind_ok_iff.mp hb
          cases r1 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hb
          | Ok val =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨name1, _, hb⟩ := bind_ok_iff.mp hb
            obtain ⟨r2, _, hb⟩ := bind_ok_iff.mp hb
            cases r2 with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
              obtain ⟨r3, _, hb⟩ := bind_ok_iff.mp hb
              cases r3 with
              | Err _ =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at hb
              | Ok val1 =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
                obtain ⟨r4, _, hb⟩ := bind_ok_iff.mp hb
                cases r4 with
                | Err _ =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame] at hb
                | Ok val2 =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
                  obtain ⟨r5, _, hb⟩ := bind_ok_iff.mp hb
                  cases r5 with
                  | Err _ =>
                    simp [core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame] at hb
                  | Ok val3 =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
                    obtain ⟨v, _, hb⟩ := bind_ok_iff.mp hb
                    have ht := congrArg Prod.snd (ControlFlow.cont.inj (Result.ok.inj hb))
                    rw [← ht]; exact hinv)
      (by
        rintro ⟨⟨xs⟩, sc⟩ p hinv hb
        unfold descriptor.schema.fields.Schema.read_enums_loop.body at hb
        cases xs with
        | nil =>
          simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok] at hb
          have ht := congrArg Prod.snd (ControlFlow.done.inj (Result.ok.inj hb))
          rw [← ht]; exact hinv
        | cons r rs =>
          simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
          obtain ⟨r1, _, hb⟩ := bind_ok_iff.mp hb
          cases r1 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hb
            rw [← (congrArg Prod.snd hb)]; exact hinv
          | Ok val =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨name1, _, hb⟩ := bind_ok_iff.mp hb
            obtain ⟨r2, _, hb⟩ := bind_ok_iff.mp hb
            cases r2 with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
              rw [← (congrArg Prod.snd hb)]; exact hinv
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
              obtain ⟨r3, _, hb⟩ := bind_ok_iff.mp hb
              cases r3 with
              | Err _ =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at hb
                rw [← (congrArg Prod.snd hb)]; exact hinv
              | Ok val1 =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
                obtain ⟨r4, _, hb⟩ := bind_ok_iff.mp hb
                cases r4 with
                | Err _ =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame] at hb
                  rw [← (congrArg Prod.snd hb)]; exact hinv
                | Ok val2 =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
                  obtain ⟨r5, _, hb⟩ := bind_ok_iff.mp hb
                  cases r5 with
                  | Err _ =>
                    simp [core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame] at hb
                    rw [← (congrArg Prod.snd hb)]; exact hinv
                  | Ok val3 =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
                    obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                    cases hb)
      rfl h

theorem read_extensions_messages
    {self self' : descriptor.schema.Schema} {file : Std.Usize}
    {record : descriptor.record.Record} {num : Std.U32}
    {features : descriptor.schema.fields.Features} {proto3 : Bool}
    {res : core.result.Result Unit descriptor.RegistrationError}
    (h : descriptor.schema.fields.Schema.read_extensions self file record num features proto3 = .ok (res, self')) :
    self'.messages = self.messages := by
  unfold descriptor.schema.fields.Schema.read_extensions at h
  obtain ⟨rm, _, h⟩ := bind_ok_iff.mp h
  cases rm with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
    cases h.2; rfl
  | Ok decls =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.Vec.deref_eq,
      core.slice.Slice.iter, bind_ok] at h
    unfold descriptor.schema.fields.Schema.read_extensions_loop at h
    exact loop_invariant
      (body := fun (it, sc) =>
        descriptor.schema.fields.Schema.read_extensions_loop.body file features proto3 it sc)
      (I := fun s => s.2.messages = self.messages)
      (Q := fun p => p.2.messages = self.messages)
      (by
        rintro ⟨⟨xs⟩, sc⟩ ⟨⟨xs'⟩, sc'⟩ hinv hb
        unfold descriptor.schema.fields.Schema.read_extensions_loop.body at hb
        cases xs with
        | nil => simp [core.slice.iter.IteratorSliceIter.next_nil] at hb
        | cons r rs =>
          simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
          obtain ⟨r1, _, hb⟩ := bind_ok_iff.mp hb
          cases r1 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hb
          | Ok val =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨s, _, hb⟩ := bind_ok_iff.mp hb
            obtain ⟨r2, _, hb⟩ := bind_ok_iff.mp hb
            cases r2 with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
            | Ok val1 =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
              obtain ⟨v, _, hb⟩ := bind_ok_iff.mp hb
              have ht := congrArg Prod.snd (ControlFlow.cont.inj (Result.ok.inj hb))
              rw [← ht]; exact hinv)
      (by
        rintro ⟨⟨xs⟩, sc⟩ p hinv hb
        unfold descriptor.schema.fields.Schema.read_extensions_loop.body at hb
        cases xs with
        | nil =>
          simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok] at hb
          have ht := congrArg Prod.snd (ControlFlow.done.inj (Result.ok.inj hb))
          rw [← ht]; exact hinv
        | cons r rs =>
          simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
          obtain ⟨r1, _, hb⟩ := bind_ok_iff.mp hb
          cases r1 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hb
            rw [← (congrArg Prod.snd hb)]; exact hinv
          | Ok val =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨s, _, hb⟩ := bind_ok_iff.mp hb
            obtain ⟨r2, _, hb⟩ := bind_ok_iff.mp hb
            cases r2 with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
              rw [← (congrArg Prod.snd hb)]; exact hinv
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
              obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
              cases hb)
      rfl h

private theorem read_level_decl_cont
    {file : Std.Usize}
    {base : descriptor.schema.fields.Features} {proto3 : Bool}
    {levelBudgetTot : Nat} {decl : descriptor.schema.fields.Declaration}
    {ds : List descriptor.schema.fields.Declaration}
    {sc : descriptor.schema.Schema}
    {nx : alloc.vec.Vec descriptor.schema.fields.Declaration}
    {iter1 : core.slice.iter.Iter descriptor.schema.fields.Declaration}
    {sc' : descriptor.schema.Schema}
    {nx' : alloc.vec.Vec descriptor.schema.fields.Declaration}
    {xs' : List descriptor.schema.fields.Declaration}
    (hinv : schemaBudget sc + levelBudget nx.val + (declBudget decl + levelBudget ds) ≤
      levelBudgetTot)
    (hb : (do
      let r ← descriptor.schema.local decl.record
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let name1 ← name.Text.qualified decl.parent val
        let r1 ← descriptor.schema.Schema.check_symbol sc name1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let r2 ← descriptor.record.Record.merged decl.record (⟨7, by decide⟩ : Std.U32)
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let r3 ← descriptor.schema.fields.Features.inherit decl.features val1 (⟨12, by decide⟩ : Std.U32)
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let r4 ← descriptor.schema.fields.columns decl.record val2 proto3
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let (r5, next1) ← descriptor.schema.fields.enqueue nx name1 val2 decl.record (⟨3, by decide⟩ : Std.U32)
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let (r6, self1) ← descriptor.schema.fields.Schema.read_enums sc name1 decl.record (⟨4, by decide⟩ : Std.U32) base
                  let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                  match cf6 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    let (r7, self2) ←
                      descriptor.schema.fields.Schema.read_extensions self1 file decl.record (⟨6, by decide⟩ : Std.U32) val2 proto3
                    let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                    match cf7 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let i ← descriptor.record.Record.number val1 (⟨7, by decide⟩ : Std.U32)
                      let v ←
                        alloc.vec.Vec.push self2.messages
                          ({ file, «name» := name1, fields := val3, map_entry := (i != (⟨0, by decide⟩ : Std.U64)), options := val1 } :
                          descriptor.schema.Message)
                      Result.ok (ControlFlow.cont (iter1, { self2 with messages := v }, next1))
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r8 ←
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec descriptor.schema.fields.Declaration)
                          (core.convert.FromSame descriptor.RegistrationError) residual
                      Result.ok (ControlFlow.done (r8, self2))
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r7 ←
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec descriptor.schema.fields.Declaration)
                        (core.convert.FromSame descriptor.RegistrationError) residual
                    Result.ok (ControlFlow.done (r7, self1))
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r6 ←
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec descriptor.schema.fields.Declaration)
                      (core.convert.FromSame descriptor.RegistrationError) residual
                  Result.ok (ControlFlow.done (r6, sc))
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r5 ←
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec descriptor.schema.fields.Declaration)
                    (core.convert.FromSame descriptor.RegistrationError) residual
                Result.ok (ControlFlow.done (r5, sc))
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r4 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec descriptor.schema.fields.Declaration)
                  (core.convert.FromSame descriptor.RegistrationError) residual
              Result.ok (ControlFlow.done (r4, sc))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec descriptor.schema.fields.Declaration)
                (core.convert.FromSame descriptor.RegistrationError) residual
            Result.ok (ControlFlow.done (r3, sc))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec descriptor.schema.fields.Declaration)
              (core.convert.FromSame descriptor.RegistrationError) residual
          Result.ok (ControlFlow.done (r2, sc))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec descriptor.schema.fields.Declaration)
            (core.convert.FromSame descriptor.RegistrationError) residual
        Result.ok (ControlFlow.done (r1, sc))) =
      .ok (.cont (⟨xs'⟩, sc', nx')))
    (hiter : iter1.remaining = ds) :
    schemaBudget sc' + levelBudget nx'.val + levelBudget xs' ≤ levelBudgetTot := by
  obtain ⟨r, _, hb⟩ := bind_ok_iff.mp hb
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at hb
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
    obtain ⟨name1, _, hb⟩ := bind_ok_iff.mp hb
    obtain ⟨r1, _, hb⟩ := bind_ok_iff.mp hb
    cases r1 with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at hb
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
      obtain ⟨r2, _, hb⟩ := bind_ok_iff.mp hb
      cases r2 with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at hb
      | Ok val1 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
        obtain ⟨r3, _, hb⟩ := bind_ok_iff.mp hb
        cases r3 with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at hb
        | Ok val2 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
          obtain ⟨r4, hcols, hb⟩ := bind_ok_iff.mp hb
          cases r4 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hb
          | Ok val3 =>
            have hc := columns_length_le hcols
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨⟨r5, next1⟩, henq, hb⟩ := bind_ok_iff.mp hb
            cases r5 with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
            | Ok _ =>
              have he := enqueue_budget_le henq
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
              obtain ⟨⟨r6, self1⟩, henum, hb⟩ := bind_ok_iff.mp hb
              cases r6 with
              | Err _ =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at hb
              | Ok _ =>
                have hm1 := read_enums_messages henum
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
                obtain ⟨⟨r7, self2⟩, hext, hb⟩ := bind_ok_iff.mp hb
                cases r7 with
                | Err _ =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame] at hb
                | Ok _ =>
                  have hm2 := read_extensions_messages hext
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
                  obtain ⟨i, _, hb⟩ := bind_ok_iff.mp hb
                  obtain ⟨msgs, hpush, hb⟩ := bind_ok_iff.mp hb
                  have ht := ControlFlow.cont.inj (Result.ok.inj hb)
                  have hx : iter1.remaining = xs' := congrArg (fun p => p.1.remaining) ht
                  have hs : { self2 with messages := msgs } = sc' := congrArg (fun p => p.2.1) ht
                  have hn : next1 = nx' := congrArg (fun p => p.2.2) ht
                  rw [← hs, ← hn, ← hx, hiter]
                  have hdisj := allCostAt_disjoint_add
                    (show (⟨2, by decide⟩ : Std.U32) ≠ ⟨3, by decide⟩ by decide) decl.record.fields.val
                  have hp := alloc.vec.Vec.push_eq_ok_iff.mp hpush
                  have hsb : schemaBudget { self2 with messages := msgs } =
                      schemaBudget sc + 1 + val3.val.length := by
                    simp only [schemaBudget, schemaFields, hp, List.length_append, List.length_singleton,
                      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hm2, hm1]
                    omega
                  simp only [declBudget] at hinv
                  omega

private theorem read_level_decl_done
    {file : Std.Usize}
    {base : descriptor.schema.fields.Features} {proto3 : Bool}
    {decl : descriptor.schema.fields.Declaration}
    {sc : descriptor.schema.Schema}
    {nx : alloc.vec.Vec descriptor.schema.fields.Declaration}
    {iter1 : core.slice.iter.Iter descriptor.schema.fields.Declaration}
    {res : core.result.Result (alloc.vec.Vec descriptor.schema.fields.Declaration)
      descriptor.RegistrationError × descriptor.schema.Schema}
    {nx' : alloc.vec.Vec descriptor.schema.fields.Declaration}
    (hb : (do
      let r ← descriptor.schema.local decl.record
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let name1 ← name.Text.qualified decl.parent val
        let r1 ← descriptor.schema.Schema.check_symbol sc name1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let r2 ← descriptor.record.Record.merged decl.record (⟨7, by decide⟩ : Std.U32)
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let r3 ← descriptor.schema.fields.Features.inherit decl.features val1 (⟨12, by decide⟩ : Std.U32)
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let r4 ← descriptor.schema.fields.columns decl.record val2 proto3
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let (r5, next1) ← descriptor.schema.fields.enqueue nx name1 val2 decl.record (⟨3, by decide⟩ : Std.U32)
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let (r6, self1) ← descriptor.schema.fields.Schema.read_enums sc name1 decl.record (⟨4, by decide⟩ : Std.U32) base
                  let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                  match cf6 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    let (r7, self2) ←
                      descriptor.schema.fields.Schema.read_extensions self1 file decl.record (⟨6, by decide⟩ : Std.U32) val2 proto3
                    let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                    match cf7 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let i ← descriptor.record.Record.number val1 (⟨7, by decide⟩ : Std.U32)
                      let v ←
                        alloc.vec.Vec.push self2.messages
                          ({ file, «name» := name1, fields := val3, map_entry := (i != (⟨0, by decide⟩ : Std.U64)), options := val1 } :
                          descriptor.schema.Message)
                      Result.ok (ControlFlow.cont (iter1, { self2 with messages := v }, next1))
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r8 ←
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec descriptor.schema.fields.Declaration)
                          (core.convert.FromSame descriptor.RegistrationError) residual
                      Result.ok (ControlFlow.done (r8, self2))
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r7 ←
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec descriptor.schema.fields.Declaration)
                        (core.convert.FromSame descriptor.RegistrationError) residual
                    Result.ok (ControlFlow.done (r7, self1))
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r6 ←
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec descriptor.schema.fields.Declaration)
                      (core.convert.FromSame descriptor.RegistrationError) residual
                  Result.ok (ControlFlow.done (r6, sc))
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r5 ←
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec descriptor.schema.fields.Declaration)
                    (core.convert.FromSame descriptor.RegistrationError) residual
                Result.ok (ControlFlow.done (r5, sc))
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r4 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec descriptor.schema.fields.Declaration)
                  (core.convert.FromSame descriptor.RegistrationError) residual
              Result.ok (ControlFlow.done (r4, sc))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec descriptor.schema.fields.Declaration)
                (core.convert.FromSame descriptor.RegistrationError) residual
            Result.ok (ControlFlow.done (r3, sc))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec descriptor.schema.fields.Declaration)
              (core.convert.FromSame descriptor.RegistrationError) residual
          Result.ok (ControlFlow.done (r2, sc))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec descriptor.schema.fields.Declaration)
            (core.convert.FromSame descriptor.RegistrationError) residual
        Result.ok (ControlFlow.done (r1, sc))) = .ok (.done res))
    (heq : res.1 = .Ok nx') : False := by
  obtain ⟨r, _, hb⟩ := bind_ok_iff.mp hb
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at hb
    rw [← (congrArg Prod.fst hb)] at heq; cases heq
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
    obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
    obtain ⟨r1, _, hb⟩ := bind_ok_iff.mp hb
    cases r1 with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at hb
      rw [← (congrArg Prod.fst hb)] at heq; cases heq
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
      obtain ⟨r2, _, hb⟩ := bind_ok_iff.mp hb
      cases r2 with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at hb
        rw [← (congrArg Prod.fst hb)] at heq; cases heq
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
        obtain ⟨r3, _, hb⟩ := bind_ok_iff.mp hb
        cases r3 with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at hb
          rw [← (congrArg Prod.fst hb)] at heq; cases heq
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
          obtain ⟨r4, _, hb⟩ := bind_ok_iff.mp hb
          cases r4 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hb
            rw [← (congrArg Prod.fst hb)] at heq; cases heq
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨⟨r5, _⟩, _, hb⟩ := bind_ok_iff.mp hb
            cases r5 with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
              rw [← (congrArg Prod.fst hb)] at heq; cases heq
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
              obtain ⟨⟨r6, _⟩, _, hb⟩ := bind_ok_iff.mp hb
              cases r6 with
              | Err _ =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at hb
                rw [← (congrArg Prod.fst hb)] at heq; cases heq
              | Ok _ =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
                obtain ⟨⟨r7, _⟩, _, hb⟩ := bind_ok_iff.mp hb
                cases r7 with
                | Err _ =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame] at hb
                  rw [← (congrArg Prod.fst hb)] at heq; cases heq
                | Ok _ =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
                  obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                  obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                  cases hb

theorem read_level_budget_le
    {self self' : descriptor.schema.Schema} {file : Std.Usize}
    {level : Slice descriptor.schema.fields.Declaration}
    {base : descriptor.schema.fields.Features} {proto3 : Bool} {depth : Std.Usize}
    {next : alloc.vec.Vec descriptor.schema.fields.Declaration}
    (h : descriptor.schema.fields.Schema.read_level self file level base proto3 depth =
      .ok (.Ok next, self')) :
    schemaBudget self' + levelBudget next.val ≤ schemaBudget self + levelBudget level.val := by
  unfold descriptor.schema.fields.Schema.read_level descriptor.schema.fields.Schema.read_level_loop at h
  simp only [core.slice.iter.into_iter_eq_ok, bind_ok] at h
  have all : ∀ (r : core.result.Result (alloc.vec.Vec descriptor.schema.fields.Declaration)
      descriptor.RegistrationError × descriptor.schema.Schema),
      loop (fun (it, sc, nx) =>
        descriptor.schema.fields.Schema.read_level_loop.body file base proto3 depth it sc nx)
        (⟨level.val⟩, self, alloc.vec.Vec.new descriptor.schema.fields.Declaration) = .ok r →
      ∀ nx, r.1 = .Ok nx →
      schemaBudget r.2 + levelBudget nx.val ≤ schemaBudget self + levelBudget level.val := by
    intro r hr
    refine loop_invariant
      (body := fun (it, sc, nx) =>
        descriptor.schema.fields.Schema.read_level_loop.body file base proto3 depth it sc nx)
      (I := fun s => schemaBudget s.2.1 + levelBudget s.2.2.val + levelBudget s.1.remaining ≤
        schemaBudget self + levelBudget level.val)
      (Q := fun r => ∀ nx, r.1 = .Ok nx →
        schemaBudget r.2 + levelBudget nx.val ≤ schemaBudget self + levelBudget level.val)
      ?_ ?_ (by simp [alloc.vec.Vec.new, levelBudget]) hr
    · rintro ⟨⟨xs⟩, sc, nx⟩ ⟨⟨xs'⟩, sc', nx'⟩ hinv hb
      unfold descriptor.schema.fields.Schema.read_level_loop.body at hb
      cases xs with
      | nil => simp [core.slice.iter.IteratorSliceIter.next_nil] at hb
      | cons decl ds =>
        simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
        simp only [levelBudget_cons] at hinv
        split at hb
        · obtain ⟨b, _, hb⟩ := bind_ok_iff.mp hb
          split at hb
          · cases hb
          · exact read_level_decl_cont hinv hb rfl
        · exact read_level_decl_cont hinv hb rfl
    · rintro ⟨⟨xs⟩, sc, nx⟩ res hinv hb nx' heq
      unfold descriptor.schema.fields.Schema.read_level_loop.body at hb
      cases xs with
      | nil =>
        simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok] at hb
        have hdone := ControlFlow.done.inj (Result.ok.inj hb)
        have hn : nx = nx' := core.result.Result.Ok.inj ((congrArg Prod.fst hdone).trans heq)
        have hs : sc = res.2 := congrArg Prod.snd hdone
        subst hn; subst hs
        simp only [levelBudget_nil, Nat.add_zero] at hinv
        exact hinv
      | cons decl ds =>
        simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
        split at hb
        · obtain ⟨b, _, hb⟩ := bind_ok_iff.mp hb
          split at hb
          · have h1 := congrArg Prod.fst (ControlFlow.done.inj (Result.ok.inj hb))
            rw [← h1] at heq; cases heq
          · exact (read_level_decl_done hb heq).elim
        · exact (read_level_decl_done hb heq).elim
  exact all (.Ok next, self') h next rfl

private theorem read_types_loop_budget_le
    {file : Std.Usize} {base : descriptor.schema.fields.Features} {proto3 : Bool}
    {budget : Nat} {self2 self' : descriptor.schema.Schema}
    {level0 : alloc.vec.Vec descriptor.schema.fields.Declaration} {depth : Std.Usize}
    (hstart : schemaBudget self2 + levelBudget level0.val ≤ budget)
    (h : descriptor.schema.fields.Schema.read_types_loop self2 file base proto3 level0 depth =
      .ok (.Ok (), self')) :
    schemaBudget self' ≤ budget := by
  unfold descriptor.schema.fields.Schema.read_types_loop at h
  exact loop_invariant
    (body := fun (sc, lv, dp) =>
      descriptor.schema.fields.Schema.read_types_loop.body file base proto3 sc lv dp)
    (I := fun s => schemaBudget s.1 + levelBudget s.2.1.val ≤ budget)
    (Q := fun p => p.1 = .Ok () → schemaBudget p.2 ≤ budget)
    (by
      rintro ⟨sc, lv, dp⟩ ⟨sc', lv', dp'⟩ hinv hb
      unfold descriptor.schema.fields.Schema.read_types_loop.body at hb
      simp only at hb
      obtain ⟨b, _, hb⟩ := bind_ok_iff.mp hb
      split at hb
      · cases hb
      · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
        obtain ⟨⟨rl, sc1⟩, hrl, hb⟩ := bind_ok_iff.mp hb
        cases rl with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at hb
        | Ok nx =>
          have hstep := read_level_budget_le hrl
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
          have ht := ControlFlow.cont.inj (Result.ok.inj hb)
          have hs : sc1 = sc' := congrArg Prod.fst ht
          have hn : nx = lv' := congrArg (fun p => p.2.1) ht
          subst hs; subst hn
          exact Nat.le_trans hstep hinv)
    (by
      rintro ⟨sc, lv, dp⟩ res hinv hb heq
      unfold descriptor.schema.fields.Schema.read_types_loop.body at hb
      simp only at hb
      obtain ⟨b, hb_empty, hb⟩ := bind_ok_iff.mp hb
      split at hb
      · have ht := ControlFlow.done.inj (Result.ok.inj hb)
        have hs : sc = res.2 := congrArg Prod.snd ht
        subst hs
        have hlen : lv.val = [] := by
          unfold alloc.vec.Vec.is_empty at hb_empty
          have he : lv.val.isEmpty = true := by
            have h1 := Result.ok.inj hb_empty
            rw [h1]; assumption
          exact List.isEmpty_iff.mp he
        simp only [hlen, levelBudget_nil, Nat.add_zero] at hinv
        exact hinv
      · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
        obtain ⟨⟨rl, _⟩, _, hb⟩ := bind_ok_iff.mp hb
        cases rl with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at hb
          have h1 := congrArg Prod.fst hb
          rw [← h1] at heq; cases heq
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
          cases hb)
    hstart h rfl

theorem read_types_budget_le
    {self self' : descriptor.schema.Schema} {file : Std.Usize}
    {package : name.Text} {record : descriptor.record.Record}
    {base : descriptor.schema.fields.Features} {proto3 : Bool}
    (h : descriptor.schema.fields.Schema.read_types self file package record base proto3 =
      .ok (.Ok (), self')) :
    schemaBudget self' ≤ schemaBudget self + allCost record.fields.val := by
  unfold descriptor.schema.fields.Schema.read_types at h
  obtain ⟨⟨r1, self1⟩, henum, h⟩ := bind_ok_iff.mp h
  have hm1 := read_enums_messages henum
  cases r1 with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨⟨r2, self2⟩, hext, h⟩ := bind_ok_iff.mp h
    have hm2 := read_extensions_messages hext
    cases r2 with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨⟨r3, level0⟩, henq, h⟩ := bind_ok_iff.mp h
      cases r3 with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
      | Ok _ =>
        have hlev0 : levelBudget level0.val ≤ allCost record.fields.val := by
          have := enqueue_budget_le henq
          simp only [alloc.vec.Vec.new, levelBudget_nil, Nat.zero_add] at this
          exact Nat.le_trans this (allCostAt_le_allCost _ _)
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        have hsb2 : schemaBudget self2 = schemaBudget self := by
          simp [schemaBudget, schemaFields, hm2, hm1]
        have hstart : schemaBudget self2 + levelBudget level0.val ≤
            schemaBudget self + allCost record.fields.val := by
          rw [hsb2]; exact Nat.add_le_add_left hlev0 _
        exact read_types_loop_budget_le hstart h

#print axioms columns_length_le
#print axioms enqueue_budget_le
#print axioms read_level_budget_le
#print axioms read_types_budget_le

/-! ### Top-level `Schema.decode` and `field_guards.shape` bounds from raw descriptor bytes -/

theorem read_services_messages
    {self self' : descriptor.schema.Schema} {file : Std.Usize}
    {package : name.Text} {r : descriptor.record.Record}
    {res : core.result.Result Unit descriptor.RegistrationError}
    (h : descriptor.schema.files.Schema.read_services self file package r = .ok (res, self')) :
    self'.messages = self.messages := by
  unfold descriptor.schema.files.Schema.read_services at h
  obtain ⟨rm, _, h⟩ := bind_ok_iff.mp h
  cases rm with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
    cases h.2; rfl
  | Ok svcs =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.Vec.deref_eq,
      core.slice.Slice.iter, bind_ok] at h
    unfold descriptor.schema.files.Schema.read_services_loop at h
    exact loop_invariant
      (body := fun (it, sc) =>
        descriptor.schema.files.Schema.read_services_loop.body file package it sc)
      (I := fun s => s.2.messages = self.messages)
      (Q := fun p => p.2.messages = self.messages)
      (by
        rintro ⟨⟨xs⟩, sc⟩ ⟨⟨xs'⟩, sc'⟩ hinv hb
        unfold descriptor.schema.files.Schema.read_services_loop.body at hb
        cases xs with
        | nil => simp [core.slice.iter.IteratorSliceIter.next_nil] at hb
        | cons s ss =>
          simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
          obtain ⟨r1, _, hb⟩ := bind_ok_iff.mp hb
          cases r1 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hb
          | Ok val =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨name1, _, hb⟩ := bind_ok_iff.mp hb
            obtain ⟨r2, _, hb⟩ := bind_ok_iff.mp hb
            cases r2 with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
              obtain ⟨r3, _, hb⟩ := bind_ok_iff.mp hb
              cases r3 with
              | Err _ =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at hb
              | Ok val1 =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
                obtain ⟨r4, _, hb⟩ := bind_ok_iff.mp hb
                cases r4 with
                | Err _ =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame] at hb
                | Ok val2 =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
                  obtain ⟨v, _, hb⟩ := bind_ok_iff.mp hb
                  have ht := congrArg Prod.snd (ControlFlow.cont.inj (Result.ok.inj hb))
                  rw [← ht]; exact hinv)
      (by
        rintro ⟨⟨xs⟩, sc⟩ p hinv hb
        unfold descriptor.schema.files.Schema.read_services_loop.body at hb
        cases xs with
        | nil =>
          simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok] at hb
          have ht := congrArg Prod.snd (ControlFlow.done.inj (Result.ok.inj hb))
          rw [← ht]; exact hinv
        | cons s ss =>
          simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
          obtain ⟨r1, _, hb⟩ := bind_ok_iff.mp hb
          cases r1 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hb
            rw [← (congrArg Prod.snd hb)]; exact hinv
          | Ok val =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨name1, _, hb⟩ := bind_ok_iff.mp hb
            obtain ⟨r2, _, hb⟩ := bind_ok_iff.mp hb
            cases r2 with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
              rw [← (congrArg Prod.snd hb)]; exact hinv
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
              obtain ⟨r3, _, hb⟩ := bind_ok_iff.mp hb
              cases r3 with
              | Err _ =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at hb
                rw [← (congrArg Prod.snd hb)]; exact hinv
              | Ok val1 =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
                obtain ⟨r4, _, hb⟩ := bind_ok_iff.mp hb
                cases r4 with
                | Err _ =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame] at hb
                  rw [← (congrArg Prod.snd hb)]; exact hinv
                | Ok val2 =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
                  obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                  cases hb)
      rfl h

theorem read_file_budget_le
    {self self' : descriptor.schema.Schema} {bytes : Slice Std.U8}
    (h : descriptor.schema.files.Schema.read_file self bytes = .ok (.Ok (), self')) :
    schemaBudget self' ≤ schemaBudget self + bytes.val.length := by
  unfold descriptor.schema.files.Schema.read_file at h
  obtain ⟨r, hr, h⟩ := bind_ok_iff.mp h
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok rec =>
    have hrec := (record_parse_bound hr).2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, _, h⟩ := bind_ok_iff.mp h
    cases r1 with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok file =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨o, _, h⟩ := bind_ok_iff.mp h
      split at h
      · cases h
      · obtain ⟨s, _, h⟩ := bind_ok_iff.mp h
        obtain ⟨b1, _, h⟩ := bind_ok_iff.mp h
        split at h
        · obtain ⟨r2, _, h⟩ := bind_ok_iff.mp h
          cases r2 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at h
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
            obtain ⟨v, _, h⟩ := bind_ok_iff.mp h
            have ht := congrArg Prod.snd (Result.ok.inj h)
            subst ht
            simp only [schemaBudget, schemaFields]
            omega
        · obtain ⟨r2, _, h⟩ := bind_ok_iff.mp h
          cases r2 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at h
          | Ok proto3 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
            obtain ⟨r3, _, h⟩ := bind_ok_iff.mp h
            cases r3 with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at h
            | Ok base =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
              obtain ⟨⟨r4, self1⟩, hrt, h⟩ := bind_ok_iff.mp h
              cases r4 with
              | Err _ =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at h
              | Ok _ =>
                have ht1 := read_types_budget_le hrt
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
                obtain ⟨⟨r5, self2⟩, hrs, h⟩ := bind_ok_iff.mp h
                cases r5 with
                | Err _ =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame] at h
                | Ok _ =>
                  have hm2 := read_services_messages hrs
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
                  obtain ⟨v, _, h⟩ := bind_ok_iff.mp h
                  have ht := congrArg Prod.snd (Result.ok.inj h)
                  subst ht
                  simp only [schemaBudget, schemaFields, hm2] at ht1 ⊢
                  omega

private theorem schema_decode_loop_budget_le
    {iter : core.slice.iter.Iter wire.Field} {schema schema' : descriptor.schema.Schema}
    {budget : Nat} (hstart : schemaBudget schema + allCost iter.remaining ≤ budget)
    (h : descriptor.schema.Schema.decode_loop iter schema = .ok (.Ok schema')) :
    schemaBudget schema' ≤ budget := by
  unfold descriptor.schema.Schema.decode_loop at h
  exact loop_invariant
    (body := fun (it, sc) => descriptor.schema.Schema.decode_loop.body it sc)
    (I := fun s => schemaBudget s.2 + allCost s.1.remaining ≤ budget)
    (Q := fun r => ∀ out, r = .Ok out → schemaBudget out ≤ budget)
    (by
      rintro ⟨⟨xs⟩, sc⟩ ⟨⟨xs'⟩, sc'⟩ hinv hb
      unfold descriptor.schema.Schema.decode_loop.body at hb
      cases xs with
      | nil =>
        simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok] at hb
        obtain ⟨r, _, hb⟩ := bind_ok_iff.mp hb
        cases r with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at hb
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
          cases hb
      | cons f fs =>
        simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
        obtain ⟨b, hb_pay, hb⟩ := bind_ok_iff.mp hb
        cases b with
        | false =>
          have ht := ControlFlow.cont.inj (Result.ok.inj hb)
          have hx : ({ remaining := fs } : core.slice.iter.Iter wire.Field) = ⟨xs'⟩ :=
            congrArg Prod.fst ht
          have hs : sc = sc' := congrArg Prod.snd ht
          cases hx; subst hs
          simp only [allCost_cons] at hinv
          change schemaBudget sc + allCost xs' ≤ budget
          omega
        | true =>
          obtain ⟨rb, hrb, hb⟩ := bind_ok_iff.mp hb
          cases rb with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hb
          | Ok bs =>
            have ⟨v, hfv, hvb⟩ := record_bytes_eq hrb
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨⟨r1, sc1⟩, hrf, hb⟩ := bind_ok_iff.mp hb
            cases r1 with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
            | Ok _ =>
              have hstep := read_file_budget_le hrf
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
              have ht := ControlFlow.cont.inj (Result.ok.inj hb)
              have hx : ({ remaining := fs } : core.slice.iter.Iter wire.Field) = ⟨xs'⟩ :=
                congrArg Prod.fst ht
              have hs : sc1 = sc' := congrArg Prod.snd ht
              cases hx; subst hs
              simp only [allCost_cons, fieldCost, hfv, hvb] at hinv
              change schemaBudget sc1 + allCost xs' ≤ budget
              omega)
    (by
      rintro ⟨⟨xs⟩, sc⟩ res hinv hb out heq
      unfold descriptor.schema.Schema.decode_loop.body at hb
      cases xs with
      | nil =>
        simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok] at hb
        obtain ⟨r, _, hb⟩ := bind_ok_iff.mp hb
        cases r with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at hb
          rw [← hb] at heq; cases heq
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
          have ht := ControlFlow.done.inj (Result.ok.inj hb)
          have : sc = out := core.result.Result.Ok.inj (ht.trans heq)
          subst this
          simp only [allCost_nil, Nat.add_zero] at hinv
          exact hinv
      | cons f fs =>
        simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
        obtain ⟨b, _, hb⟩ := bind_ok_iff.mp hb
        cases b with
        | false => cases hb
        | true =>
          obtain ⟨rb, _, hb⟩ := bind_ok_iff.mp hb
          cases rb with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hb
            rw [← hb] at heq; cases heq
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨⟨r1, _⟩, _, hb⟩ := bind_ok_iff.mp hb
            cases r1 with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
              rw [← hb] at heq; cases heq
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
              cases hb)
    hstart h schema' rfl

/-- Universal bound on any schema decoded from raw descriptor bytes:
    the total number of messages plus the total number of fields across all
    messages is at most the descriptor byte length, which is capped at 16 MiB. -/
theorem schema_decode_budget_le {bytes : Slice Std.U8} {schema : descriptor.schema.Schema}
    (h : descriptor.schema.Schema.decode bytes = .ok (.Ok schema)) :
    bytes.val.length ≤ 16777216 ∧
      schema.messages.val.length + schemaFields schema ≤ bytes.val.length := by
  unfold descriptor.schema.Schema.decode at h
  obtain ⟨r, hr, h⟩ := bind_ok_iff.mp h
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok rec =>
    have ⟨hcap, hcost⟩ := record_parse_bound hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.Vec.deref_eq,
      core.slice.Slice.iter, bind_ok] at h
    refine ⟨hcap, ?_⟩
    exact schema_decode_loop_budget_le
      (by simp [schemaBudget, schemaFields, alloc.vec.Vec.new]; exact hcost) h

/-- Combining `schema_decode_budget_le` with `ShapeBound`: every resource's
    writer guard shape has at most `bytes.val.length` messages and at most
    `bytes.val.length` total members (hence at most 16,777,216 each). -/
theorem shape_bounds_of_decode {bytes : Slice Std.U8} {schema : descriptor.schema.Schema}
    {resource : descriptor.Resource} {sh : guards.Shape}
    (hdec : descriptor.schema.Schema.decode bytes = .ok (.Ok schema))
    (hsh : descriptor.field_guards.shape schema resource = .ok (.Ok sh)) :
    bytes.val.length ≤ 16777216 ∧
      sh.messages.val.length ≤ bytes.val.length ∧
      (sh.messages.val.map (fun ms => ms.val.length)).sum ≤ bytes.val.length := by
  have hcap := (schema_decode_budget_le hdec).1
  have htot := (schema_decode_budget_le hdec).2
  have hlen := shape_length hsh
  have hmem := shape_members hsh
  refine ⟨hcap, ?_, ?_⟩
  · exact Nat.le_trans hlen (Nat.le_trans (Nat.le_add_right _ _) htot)
  · exact Nat.le_trans hmem (Nat.le_trans (Nat.le_add_left _ _) htot)

#print axioms schema_decode_budget_le
#print axioms shape_bounds_of_decode

end AuthzProof.SchemaTotalBound
