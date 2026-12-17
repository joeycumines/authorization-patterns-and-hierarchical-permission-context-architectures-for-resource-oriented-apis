module
public import AuthzProof.Denial

/-! Totality and exact membership behavior of `rpc_short` and
    `contains_rpc`, the last-slash short name used by handler checks. -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.Rpc
open AuthzProof
open AuthzProof.ServerHelpers

private theorem drop_head_eq {α : Type} {value : List α} {start : Std.Usize}
    {x : α} {rest : List α} (h : start.val < value.length)
    (hd : value.drop start.val = x :: rest) :
    value[start.val] = x ∧ value.drop (start.val + 1) = rest := by
  rw [List.drop_eq_getElem_cons h] at hd
  injection hd with hval htail
  exact ⟨hval, htail⟩

private theorem rpc_start_aux (bytes : Slice Std.U8) :
    ∀ (rest : List Std.U8) (index start : Std.Usize),
      index.val + rest.length = bytes.val.length →
      bytes.val.drop index.val = rest →
      start.val ≤ index.val →
      ∃ n final, n ≤ rest.length + 1 ∧
        Runs (fun state : Std.Usize × Std.Usize =>
          server.rpc_short_loop0.body bytes state.1 state.2) (index, start) n (.ok final) ∧
        final.val ≤ bytes.val.length := by
  intro rest
  induction rest with
  | nil =>
    intro index start hfit hdrop hle
    have hnot : ¬ index < Slice.len bytes := by
      show ¬ index.val < bytes.val.length
      simp at hfit
      omega
    refine ⟨1, start, Nat.le_refl _, .done ?_, by omega⟩
    simp [server.rpc_short_loop0.body, hnot]
  | cons b tail ih =>
    intro index start hfit hdrop hle
    have hlt : index.val < bytes.val.length := by simp at hfit; omega
    have hcond : index < Slice.len bytes := hlt
    have hhead := drop_head_eq hlt hdrop
    have htail : bytes.val.drop (index.val + 1) = tail := hhead.2
    have hidx : Slice.index_usize bytes index = .ok b := by
      simpa only [hhead.1] using Slice.index_usize_of_lt bytes index hlt
    have hbound : index.val + 1 < UScalarTy.Usize.size := by
      have := bytes.bound; omega
    let next : Std.Usize := ⟨index.val + 1, hbound⟩
    have hnext : index + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
      UScalar.add_of_lt index _ hbound
    let slash : Std.U8 := ⟨47, by decide⟩
    have hfitNext : next.val + tail.length = bytes.val.length := by
      show index.val + 1 + tail.length = bytes.val.length
      simp at hfit; omega
    by_cases hslash : b = slash
    · have hstep : server.rpc_short_loop0.body bytes index start =
          .ok (.cont (next, next)) := by
        simp [server.rpc_short_loop0.body, hcond, hidx, slash, hslash, hnext]
      obtain ⟨n, final, bound, run, hfinal⟩ :=
        ih next next hfitNext htail (Nat.le_refl _)
      refine ⟨n + 1, final, Nat.succ_le_succ bound, .cont hstep run, hfinal⟩
    · have hstep : server.rpc_short_loop0.body bytes index start =
          .ok (.cont (next, start)) := by
        simp [server.rpc_short_loop0.body, hcond, hidx, slash, hslash, hnext]
      obtain ⟨n, final, bound, run, hfinal⟩ :=
        ih next start hfitNext htail (by show start.val ≤ index.val + 1; omega)
      refine ⟨n + 1, final, Nat.succ_le_succ bound, .cont hstep run, hfinal⟩

private theorem rpc_short_start_total (bytes : Slice Std.U8) :
    ∃ start, server.rpc_short_loop0 bytes (⟨0, by decide⟩ : Std.Usize)
        (⟨0, by decide⟩ : Std.Usize) = .ok start ∧
      start.val ≤ bytes.val.length := by
  obtain ⟨n, final, bound, run, hfinal⟩ :=
    rpc_start_aux bytes bytes.val (⟨0, by decide⟩ : Std.Usize)
      (⟨0, by decide⟩ : Std.Usize) (by simp) (by simp) (by simp)
  have steps : n ≤ LoopBound.steps
      ((⟨0, by decide⟩ : Std.Usize), (⟨0, by decide⟩ : Std.Usize)) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := bytes.bound
    omega
  have exec : server.rpc_short_loop0 bytes (⟨0, by decide⟩ : Std.Usize)
      (⟨0, by decide⟩ : Std.Usize) = .ok final := by
    unfold server.rpc_short_loop0 loop
    exact run.iterate_eq steps
  exact ⟨final, exec, hfinal⟩

private theorem rpc_tail_aux (bytes : Slice Std.U8) :
    ∀ (rest : List Std.U8) (index : Std.Usize) (tail : alloc.vec.Vec Std.U8),
      index.val + rest.length = bytes.val.length →
      bytes.val.drop index.val = rest →
      tail.val.length + rest.length ≤ bytes.val.length →
      ∃ n out, n ≤ rest.length + 1 ∧
        Runs (fun state : Std.Usize × alloc.vec.Vec Std.U8 =>
          server.rpc_short_loop1.body bytes state.1 state.2) (index, tail) n (.ok out) ∧
        out.val = tail.val ++ rest ∧ out.val.length ≤ bytes.val.length := by
  intro rest
  induction rest with
  | nil =>
    intro index tail hfit hdrop hbound
    have hnot : ¬ index < Slice.len bytes := by
      show ¬ index.val < bytes.val.length
      simp at hfit
      omega
    refine ⟨1, tail, Nat.le_refl _, .done ?_, by simp, by simpa using hbound⟩
    simp [server.rpc_short_loop1.body, hnot]
  | cons b tail ih =>
    intro index acc hfit hdrop hbound
    have hlt : index.val < bytes.val.length := by simp at hfit; omega
    have hcond : index < Slice.len bytes := hlt
    have hhead := drop_head_eq hlt hdrop
    have htail : bytes.val.drop (index.val + 1) = tail := hhead.2
    have hidx : Slice.index_usize bytes index = .ok b := by
      simpa only [hhead.1] using Slice.index_usize_of_lt bytes index hlt
    have hroom : acc.val.length + 1 < UScalarTy.Usize.size := by
      have := bytes.bound
      simp only [List.length_cons] at hbound
      omega
    let out1 : alloc.vec.Vec Std.U8 := ⟨acc.val ++ [b], by simpa using hroom⟩
    have hpush : alloc.vec.Vec.push acc b = .ok out1 :=
      alloc.vec.Vec.push_of_lt acc b hroom
    have hboundAdd : index.val + 1 < UScalarTy.Usize.size := by
      have := bytes.bound; omega
    let next : Std.Usize := ⟨index.val + 1, hboundAdd⟩
    have hnext : index + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
      UScalar.add_of_lt index _ hboundAdd
    have hstep : server.rpc_short_loop1.body bytes index acc =
        .ok (.cont (next, out1)) := by
      simp [server.rpc_short_loop1.body, hcond, hidx, hpush, hnext]
    have hfitNext : next.val + tail.length = bytes.val.length := by
      show index.val + 1 + tail.length = bytes.val.length
      simp at hfit; omega
    have hlenNext : out1.val.length + tail.length ≤ bytes.val.length := by
      change (acc.val ++ [b]).length + tail.length ≤ bytes.val.length
      simp only [List.length_append, List.length_singleton] at *
      simp only [List.length_cons] at hbound
      omega
    obtain ⟨n, out, bound, run, hval, hlen⟩ :=
      ih next out1 hfitNext htail hlenNext
    refine ⟨n + 1, out, Nat.succ_le_succ bound, .cont hstep run, ?_, hlen⟩
    rw [hval]
    simp [out1, List.append_assoc]

private theorem rpc_short_tail_total (bytes : Slice Std.U8)
    (start : Std.Usize) (hstart : start.val ≤ bytes.val.length) :
    ∃ tail, server.rpc_short_loop1 bytes start (alloc.vec.Vec.new Std.U8) = .ok tail ∧
      tail.val.length ≤ bytes.val.length := by
  let rest := bytes.val.drop start.val
  have hdrop : bytes.val.drop start.val = rest := rfl
  have hfit : start.val + rest.length = bytes.val.length := by
    simp only [rest, List.length_drop]
    omega
  have hbound : (alloc.vec.Vec.new Std.U8).val.length + rest.length ≤
      bytes.val.length := by
    rw [alloc.vec.Vec.new_val, List.length_nil, Nat.zero_add]
    simp only [rest, List.length_drop]
    omega
  obtain ⟨n, out, bound, run, _, hlen⟩ :=
    rpc_tail_aux bytes rest start (alloc.vec.Vec.new Std.U8) hfit hdrop hbound
  have steps : n ≤ LoopBound.steps
      (start, (alloc.vec.Vec.new Std.U8 : alloc.vec.Vec Std.U8)) := by
    show n ≤ UScalarTy.Usize.size - start.val
    have := bytes.bound
    have hrestLen : rest.length = bytes.val.length - start.val := by
      simp [rest, List.length_drop]
    omega
  have exec : server.rpc_short_loop1 bytes start (alloc.vec.Vec.new Std.U8) =
      .ok out := by
    unfold server.rpc_short_loop1 loop
    exact run.iterate_eq steps
  exact ⟨out, exec, hlen⟩

theorem rpc_short_total (rpc : name.Text) :
    ∃ out, server.rpc_short rpc = .ok out ∧ out.val.length ≤ rpc.val.length := by
  obtain ⟨start, hstart, hstartLe⟩ := rpc_short_start_total rpc
  obtain ⟨tail, htail, htailLen⟩ := rpc_short_tail_total rpc start hstartLe
  rcases Utf8.parse_total tail with ⟨_, hparse⟩ | ⟨_, hparse⟩
  · refine ⟨tail, ?_, htailLen⟩
    simp only [server.rpc_short, textAsBytes, bind_ok, hstart, htail,
      alloc.vec.Vec.deref_eq, hparse]
  · let empty : name.Text := (Str.ofBytes []).bytes
    have hempLen : empty.val.length = 0 := rfl
    refine ⟨empty, ?_, by simp [hempLen]⟩
    simp only [server.rpc_short, textAsBytes, bind_ok, hstart, htail,
      alloc.vec.Vec.deref_eq, hparse, textFrom]
    simp only [empty]

theorem contains_rpc_exact (method : descriptor.Method) (values : Slice name.Text) :
    ∃ b, server.contains_rpc method values = .ok b ∧
      (b = true ↔ method.rpc ∈ values.val ∨
        ∃ t, server.rpc_short method.rpc = .ok t ∧ t ∈ values.val) := by
  obtain ⟨b1, hc1, hc1i⟩ := contains_exact values method.rpc
  cases b1 with
  | true =>
    refine ⟨true, by simp [server.contains_rpc, hc1], ?_⟩
    constructor
    · intro _
      rcases hc1i.mp rfl with ⟨x, hx, rfl⟩
      exact Or.inl hx
    · intro _; rfl
  | false =>
    have hnotmem : method.rpc ∉ values.val := by
      intro hmem
      have hT := hc1i.mpr ⟨method.rpc, hmem, rfl⟩
      cases hT
    obtain ⟨t, ht, _⟩ := rpc_short_total method.rpc
    obtain ⟨b2, hc2, hc2i⟩ := contains_exact values t
    refine ⟨b2, by simp [server.contains_rpc, hc1, ht, hc2], ?_⟩
    constructor
    · intro hb2
      rcases hc2i.mp hb2 with ⟨x, hx, hxt⟩
      exact Or.inr ⟨t, ht, by rwa [← hxt]⟩
    · rintro (hmem | ⟨t', ht', hmem⟩)
      · exact False.elim (hnotmem hmem)
      · have heq : t' = t := Result.ok.inj (ht'.symm.trans ht)
        subst t'
        exact hc2i.mpr ⟨t, hmem, rfl⟩

end AuthzProof.Rpc
