module
public import AuthzProof.BinderItemValues
public import AuthzProof.BindingReads
public import AuthzProof.Follow
public import AuthzProof.GuardsTotal

/-! Writer input collection (§4.5): provenance of reachable rows,
    `writer_container`, mask extraction (`mask_from_field`, `writer_masks`),
    upsert flag (`writer_upsert`), `resource_row`, `collect_populated`,
    and `writer_selection` (proving `GuardsTotal.Fitting`). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical
set_option linter.deprecated.syntax false

namespace AuthzProof.Binder
open Gives RequestPaths BindingReads

private theorem str_eq_of_bytes {a b : Str} (h : a.bytes.val = b.bytes.val) : a = b := by
  cases a; cases b
  exact congrArg Str.mk (Slice.val_inj h)

private theorem bytes_eq_eval (l r : Slice Std.U8) :
    name.equal l r = .ok (decide (l = r)) := by
  have val : l.val = r.val ↔ l = r := ⟨Slice.val_inj, congrArg Slice.val⟩
  by_cases h : l = r <;> simp [equalBytes, val, h]

private theorem from_utf8_total (bs : Slice Std.U8) :
    ∃ r, alloc.string.String.from_utf8 bs = .ok r ∧
      match r with
      | .Ok t => t.bytes.val = bs.val ∧ Utf8Valid bs.val
      | .Err _ => ¬ Utf8Valid bs.val :=
  Triple.total (BindingReads.owned_parse bs) trivial

theorem sound_readable {m : request.Message} (s : Sound m) : Readable m where
  tree := s.tree
  room := by have := s.rows; have := BindingReads.big; omega
  valueBytes := s.slim

private theorem paths_short {xs : List Str} (h : BindingReads.Paths xs) : GuardsTotal.Short xs := by
  intro t ht
  have := h t ht
  have := BindingReads.big
  omega

private theorem first_message_row_exact (f : request.Field) :
    request.first_message_row f = .ok (FirstChild f) := by
  unfold request.first_message_row FirstChild
  have hlen : f.values.len.val = f.values.val.length := f.values.len_val
  cases hv : f.values.val with
  | nil =>
    have emp : alloc.vec.Vec.is_empty f.values = .ok true := by
      unfold alloc.vec.Vec.is_empty; simp [hv]
    simp [emp]
  | cons v vs =>
    have emp : alloc.vec.Vec.is_empty f.values = .ok false := by
      unfold alloc.vec.Vec.is_empty; simp [hv]
    have at0 : f.values.val[(⟨0, by decide⟩ : Std.Usize).val]? = some v := by rw [hv]; rfl
    simp only [emp, bind_ok, Bool.false_eq_true, ite_false, SchemaRules.index_known at0, List.head?_cons]
    cases v <;> rfl

/-! ## Provenance: `Under` and `Held` -/

theorem ContainerAt.under {m : request.Message} {row : Std.Usize} {labels : List Str}
    {slot : Option request.Field} (h : ContainerAt m row labels slot) (hrow : Under m row) :
    ∀ f, slot = some f → ∃ r : Std.Usize, Under m r ∧ ∃ rec, m.rows.val[r.val]? = some rec ∧ f ∈ rec.fields.val := by
  induction h with
  | stop | absent => intro _ eq; cases eq
  | @field row name =>
    intro f eq
    obtain ⟨rec, atRow, atField⟩ := Option.bind_eq_some_iff.mp eq
    exact ⟨row, hrow, rec, atRow, List.mem_of_find?_eq_some atField⟩
  | @enter row name next rest child' out hstep _ ih =>
    intro f eq
    obtain ⟨fld, atFld, hfc⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨rec, atRow, atField⟩ := Option.bind_eq_some_iff.mp atFld
    obtain ⟨val, hval, hchild⟩ := Option.bind_eq_some_iff.mp hfc
    have hmem : val ∈ fld.values.val := by
      cases hv : fld.values.val with
      | nil => simp [hv] at hval
      | cons v vs => rw [hv] at hval; cases Option.some.inj hval; simp
    have hto : child' ∈ rec.fields.val.flatMap children :=
      List.mem_flatMap.mpr ⟨fld, List.mem_of_find?_eq_some atField,
        List.mem_filterMap.mpr ⟨val, hmem, hchild⟩⟩
    obtain ⟨n, hn⟩ := hrow
    exact ih ⟨n + 1, .step hn atRow hto⟩ f eq

theorem ItemAt.under {m : request.Message} {path : Str} {index r : Std.Usize}
    (h : ItemAt m path index (some r)) : Under m r := by
  obtain ⟨slot, ⟨labels, _, hcont⟩, eq⟩ := h
  obtain ⟨v, hfv, hchild⟩ := Option.bind_eq_some_iff.mp eq.symm
  obtain ⟨f, rfl, hv⟩ := Option.bind_eq_some_iff.mp hfv
  obtain ⟨parent, ⟨n, hn⟩, rec, atRow, hf⟩ := hcont.under (Under.root m) f rfl
  have hto : r ∈ rec.fields.val.flatMap children :=
    List.mem_flatMap.mpr ⟨f, hf, List.mem_filterMap.mpr ⟨v, List.mem_of_getElem? hv, hchild⟩⟩
  exact ⟨n + 1, .step hn atRow hto⟩

theorem atField_held {m : request.Message} (sound : Sound m) {row : Std.Usize} {name : Str}
    {f : request.Field} (hrow : Under m row) (h : AtField m row name = some f) : Held m f := by
  obtain ⟨rec, atRow, atField⟩ := Option.bind_eq_some_iff.mp h
  exact sound.held hrow atRow (List.mem_of_find?_eq_some atField)

/-! ## `writer_container` -/

def WriterContainerOf (body out : Str) : Prop :=
  ∃ part, SchemaRules.ContainerAt body.bytes.val 0 part ∧
    out = part.getD (Str.ofBytes [114, 101, 113, 117, 101, 115, 116, 115])

theorem WriterContainerOf.unique {body a b : Str}
    (h : WriterContainerOf body a) (j : WriterContainerOf body b) : a = b := by
  obtain ⟨pa, hpa, rfl⟩ := h
  obtain ⟨pb, hpb, rfl⟩ := j
  have peq : pa = pb := by
    cases pa with
    | none =>
      cases pb with
      | none => rfl
      | some tb => obtain ⟨k, hk, hbk, _, _⟩ := hpb; exact (hpa k hk hbk).elim
    | some ta =>
      cases pb with
      | none => obtain ⟨k, hk, hbk, _, _⟩ := hpa; exact (hpb k hk hbk).elim
      | some tb =>
        obtain ⟨i, hi, hbi, hfi, ea⟩ := hpa
        obtain ⟨k, hk, hbk, hfk, eb⟩ := hpb
        have eq : i = k := by
          rcases Nat.lt_trichotomy i k with lt | eq | gt
          · exact (hfk i hi lt hbi).elim
          · exact eq
          · exact (hfi k hk gt hbk).elim
        subst k; exact congrArg some (str_eq_of_bytes (ea.trans eb.symm))
  rw [peq]

theorem WriterContainerOf.input {body out : Str}
    (valid : Utf8Valid body.bytes.val) (h : WriterContainerOf body out) :
    Utf8Valid out.bytes.val ∧ out.bytes.val.length ≤ max 8 body.bytes.val.length := by
  obtain ⟨part, hpart, rfl⟩ := h
  cases part with
  | none =>
    refine ⟨?_, by change 8 ≤ max 8 _; omega⟩
    exact Utf8Valid.of_ascii (by decide)
  | some c =>
    obtain ⟨j, _, hbr, _, eq⟩ := hpart
    have hj_lt : j < body.bytes.val.length := (List.getElem?_eq_some_iff.mp hbr.1).1
    have hbd : Utf8Boundary body.bytes.val j :=
      (valid.boundary_iff j).mpr ⟨Nat.le_of_lt hj_lt, by
        rw [List.drop_eq_getElem_cons hj_lt, (List.getElem?_eq_some_iff.mp hbr.1).2]; rfl⟩
    exact ⟨eq ▸ hbd.2.1, by simp only [Option.getD_some]; rw [eq, List.length_take]; omega⟩

theorem writer_container_exact (body : Str) :
    Gives Eq (request.writer_container body) (WriterContainerOf body) := by
  refine of_total ?_ (fun _ _ => WriterContainerOf.unique)
  obtain ⟨part, _, hrun, rfl, hlaw⟩ := SchemaRules.container_gives body
  have hpart := (hlaw part).mpr rfl
  unfold request.writer_container
  simp only [alloc.string.String.from_str, alloc.string.String.deref, bind_ok]
  rw [show alloc.string.String.as_str body = .ok body from rfl, bind_ok, hrun, bind_ok]
  cases part with
  | none => exact ⟨Str.ofBytes [114, 101, 113, 117, 101, 115, 116, 115], rfl, none, hpart, rfl⟩
  | some c => exact ⟨c, rfl, some c, hpart, rfl⟩

/-! ## Mask extraction (`maybe_push_mask_value`, `append_mask_paths`, `mask_from_field`) -/

def MaskValueOf (v : request.Value) : List Str → List Str → Prop :=
  match v with
  | .Bytes bs => fun before after =>
      Pick (Utf8Valid bs.val) (fun out => ∃ t : Str, t.bytes.val = bs.val ∧ out = before ++ [t])
        (· = before) after
  | .Word _ | .Message _ => fun before after => after = before

private theorem mask_value_unique {v : request.Value} {before a b : List Str}
    (h : MaskValueOf v before a) (j : MaskValueOf v before b) : a = b := by
  cases v with
  | Word _ | Message _ => exact h.trans j.symm
  | Bytes bs =>
    dsimp only [MaskValueOf] at h j
    by_cases hv : Utf8Valid bs.val
    · rw [pick_true hv] at h j
      obtain ⟨ta, hta, rfl⟩ := h
      obtain ⟨tb, htb, rfl⟩ := j
      cases str_eq_of_bytes (hta.trans htb.symm); rfl
    · rw [pick_false hv] at h j
      exact h.trans j.symm

private theorem maybe_push_mask_runs (v : request.Value) (paths : alloc.vec.Vec Str)
    (slim : ∀ bs, v = .Bytes bs → bs.val.length ≤ Aeneas.Bounded.Capacity.isizeMax)
    (room : paths.val.length + 1 < UScalarTy.Usize.size) :
    ∃ out, request.maybe_push_mask_value v paths = .ok out ∧ MaskValueOf v paths.val out.val := by
  unfold request.maybe_push_mask_value MaskValueOf
  cases v with
  | Word _ | Message _ => exact ⟨paths, rfl, rfl⟩
  | Bytes bs =>
    have hbs := slim bs rfl
    dsimp only
    have hcopy : alloc.slice.Slice.to_vec core.clone.CloneU8 bs = .ok ⟨bs.val, bs.bound⟩ :=
      (Storage.byte_copy ⟨bs.val, bs.bound⟩ hbs).1
    rw [show bs.deref = bs from rfl, hcopy, bind_ok]
    obtain ⟨r, hrun, hr⟩ := from_utf8_total ⟨bs.val, bs.bound⟩
    rw [hrun, bind_ok]
    cases r with
    | Ok t =>
      obtain ⟨out, hpush, hout⟩ := Triple.total (Triple.push_spec paths t) room
      exact ⟨out, hpush, .inl ⟨hr.2, t, hr.1, hout⟩⟩
    | Err _ =>
      exact ⟨paths, rfl, .inr ⟨hr, rfl⟩⟩

inductive MaskValuesOf : List request.Value → List Str → List Str → Prop
  | nil : MaskValuesOf [] acc acc
  | cons : MaskValueOf v acc mid → MaskValuesOf vs mid out → MaskValuesOf (v :: vs) acc out

private theorem mask_values_unique {vs acc a b}
    (h : MaskValuesOf vs acc a) (j : MaskValuesOf vs acc b) : a = b := by
  induction h with
  | nil => cases j; rfl
  | cons hv _ ih => cases j with | cons jv jt => cases mask_value_unique hv jv; exact ih jt

private theorem append_mask_values_runs (pf : request.Field)
    (slim : ∀ bs, .Bytes bs ∈ pf.values.val → bs.val.length ≤ Aeneas.Bounded.Capacity.isizeMax) :
    ∀ (m : Nat) (j : Std.Usize) (paths : alloc.vec.Vec Str),
      j.val ≤ pf.values.val.length → pf.values.val.length - j.val = m →
      paths.val.length + m < UScalarTy.Usize.size →
      ∃ n out, n ≤ m + 1 ∧
        Runs (fun (s : alloc.vec.Vec Str × Std.Usize) => request.append_mask_paths_loop.body pf s.1 s.2)
          (paths, j) n (.ok out) ∧
        MaskValuesOf (pf.values.val.drop j.val) paths.val out.val := by
  intro m
  induction m with
  | zero =>
    intro j paths hj hm _
    have not_lt : ¬ j < pf.values.len := by change ¬ j.val < pf.values.len.val; rw [pf.values.len_val]; omega
    refine ⟨1, paths, Nat.le_refl _, .done ?_, by rw [List.drop_eq_nil_of_le (by omega)]; exact .nil⟩
    simp only [request.append_mask_paths_loop.body, ite_eq_right not_lt]
  | succ m ih =>
    intro j paths hj hm room
    have lt : j.val < pf.values.val.length := by omega
    have j_lt : j < pf.values.len := by change j.val < pf.values.len.val; rw [pf.values.len_val]; exact lt
    have atJ : pf.values.val[j.val]? = some pf.values.val[j.val] := List.getElem?_eq_getElem lt
    obtain ⟨paths1, hp1, hmv⟩ := maybe_push_mask_runs pf.values.val[j.val] paths
      (fun bs h => slim bs (List.mem_of_getElem? (h ▸ atJ))) (by omega)
    have hlen1 : paths1.val.length ≤ paths.val.length + 1 := by
      cases hv : pf.values.val[j.val] with
      | Word _ | Message _ =>
        rw [hv] at hmv; change paths1.val = paths.val at hmv; rw [hmv]; omega
      | Bytes bs =>
        rw [hv] at hmv
        rcases hmv with ⟨_, t, _, eq⟩ | ⟨_, eq⟩
        · rw [eq, List.length_append, List.length_singleton]; exact Nat.le_refl _
        · rw [eq]; omega
    have j1_room : j.val + 1 < UScalarTy.Usize.size := by have := pf.values.bound; omega
    have inc : (j + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok ⟨j.val + 1, j1_room⟩ :=
      UScalar.add_of_lt j (⟨1, by decide⟩ : Std.Usize) j1_room
    have step : request.append_mask_paths_loop.body pf paths j = .ok (.cont (paths1, ⟨j.val + 1, j1_room⟩)) := by
      simp only [request.append_mask_paths_loop.body, ite_eq_left j_lt,
        SchemaRules.index_known atJ, bind_ok, hp1, inc]
    obtain ⟨n, out, hn, hrun, htail⟩ := ih ⟨j.val + 1, j1_room⟩ paths1 (by change j.val + 1 ≤ _; omega)
      (by change pf.values.val.length - (j.val + 1) = m; omega) (by omega)
    refine ⟨n + 1, out, Nat.succ_le_succ hn, .cont step hrun, ?_⟩
    rw [List.drop_eq_getElem_cons lt]
    exact .cons hmv htail

def AppendMaskPathsOf (row : request.Row) (before after : List Str) : Prop :=
  match named row (pb%"paths").bytes.val with
  | none => after = before
  | some pf => MaskValuesOf pf.values.val before after

private theorem append_mask_paths_unique {row before a b}
    (h : AppendMaskPathsOf row before a) (j : AppendMaskPathsOf row before b) : a = b := by
  unfold AppendMaskPathsOf at h j
  cases hf : named row (pb%"paths").bytes.val with
  | none => rw [hf] at h j; exact h.trans j.symm
  | some pf => rw [hf] at h j; exact mask_values_unique h j

private theorem append_mask_paths_runs (row : request.Row) (paths : alloc.vec.Vec Str)
    (light : ∀ f ∈ row.fields.val, f.values.val.length ≤ 268435456 ∧
      ∀ b, .Bytes b ∈ f.values.val → b.val.length ≤ 16777216)
    (room : paths.val.length + 268435456 < UScalarTy.Usize.size) :
    ∃ out, request.append_mask_paths row paths = .ok out ∧
      AppendMaskPathsOf row paths.val out.val ∧
      out.val.length ≤ paths.val.length + 268435456 := by
  obtain ⟨o, hfind, hspec⟩ := Triple.total (field_spec row
    (Array.to_slice (Array.make (⟨5, by decide⟩ : Std.Usize)
      [(⟨112, by decide⟩ : Std.U8), (⟨97, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8),
       (⟨104, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8)]))) trivial
  unfold request.append_mask_paths
  simp only [lift, bind_ok, hfind]
  have hval : (Array.to_slice (Array.make (⟨5, by decide⟩ : Std.Usize)
      [(⟨112, by decide⟩ : Std.U8), (⟨97, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8),
       (⟨104, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8)])).val =
      (pb%"paths").bytes.val := rfl
  rw [hval] at hspec
  subst o
  cases hf : named row (pb%"paths").bytes.val with
  | none => exact ⟨paths, rfl, by simp [AppendMaskPathsOf, hf], by omega⟩
  | some pf =>
    have ⟨hfew, hslim⟩ := light pf (List.mem_of_find?_eq_some hf)
    obtain ⟨n, out, hn, hrun, hvals⟩ := append_mask_values_runs pf
      (fun b hb => Nat.le_trans (hslim b hb) (by decide))
      pf.values.val.length ⟨0, by decide⟩ paths (Nat.zero_le _) (by simp) (by omega)
    have budget : n ≤ LoopBound.steps (paths, (⟨0, by decide⟩ : Std.Usize)) := by
      simp only [LoopBound.steps]
      have := pf.values.bound
      omega
    have call : request.append_mask_paths_loop paths pf ⟨0, by decide⟩ = .ok out :=
      hrun.iterate_eq budget
    have grow : ∀ vs acc res, MaskValuesOf vs acc res → res.length ≤ acc.length + vs.length := by
      intro vs acc res hm
      induction hm with
      | nil => simp
      | @cons v acc mid vs out hv _ ih =>
        have hstep : mid.length ≤ acc.length + 1 := by
          cases v with
          | Word _ | Message _ => change mid = acc at hv; rw [hv]; omega
          | Bytes bs =>
            rcases hv with ⟨_, t, _, eq⟩ | ⟨_, eq⟩
            · rw [eq, List.length_append, List.length_singleton]; exact Nat.le_refl _
            · rw [eq]; omega
        simp only [List.length_cons]; omega
    have hlen := grow _ _ _ (by simpa using hvals)
    exact ⟨out, call, by simpa [AppendMaskPathsOf, hf] using hvals, by omega⟩

inductive MaskEntriesOf (m : request.Message) : List request.Value → Bool → List Str → Bool → List Str → Prop
  | nil : MaskEntriesOf m [] saw acc saw acc
  | word : MaskEntriesOf m vs saw acc saw' out → MaskEntriesOf m (.Word w :: vs) saw acc saw' out
  | bytes : MaskEntriesOf m vs saw acc saw' out → MaskEntriesOf m (.Bytes b :: vs) saw acc saw' out
  | msg : m.rows.val[rid.val]? = some row → AppendMaskPathsOf row acc mid →
      MaskEntriesOf m vs true mid saw' out → MaskEntriesOf m (.Message rid :: vs) saw acc saw' out

private theorem mask_entries_unique {m vs saw acc s1 o1 s2 o2}
    (h : MaskEntriesOf m vs saw acc s1 o1) (j : MaskEntriesOf m vs saw acc s2 o2) :
    s1 = s2 ∧ o1 = o2 := by
  induction h with
  | nil => cases j; exact ⟨rfl, rfl⟩
  | word _ ih => cases j with | word j' => exact ih j'
  | bytes _ ih => cases j with | bytes j' => exact ih j'
  | msg hr ha _ ih =>
    cases j with
    | msg jr ja jt =>
      cases hr.symm.trans jr
      cases append_mask_paths_unique ha ja
      exact ih jt

def MaskFromFieldOf (m : request.Message) (f : request.Field) (out : Option (alloc.vec.Vec Str)) : Prop :=
  ∃ paths saw, MaskEntriesOf m f.values.val false [] saw paths ∧
    out.map Slice.val = if saw then some paths else none

theorem MaskFromFieldOf.unique {m f a b}
    (h : MaskFromFieldOf m f a) (j : MaskFromFieldOf m f b) : a = b := by
  obtain ⟨pa, sa, ha, ea⟩ := h
  obtain ⟨pb, sb, hb, eb⟩ := j
  obtain ⟨rfl, rfl⟩ := mask_entries_unique ha hb
  have heq : a.map Slice.val = b.map Slice.val := ea.trans eb.symm
  cases a <;> cases b <;> simp at heq ⊢
  exact Slice.val_inj heq

private theorem mask_from_field_loop_runs (m : request.Message) (f : request.Field)
    (sound : Sound m) (held : Held m f) :
    ∀ (k : Nat) (i : Std.Usize) (paths : alloc.vec.Vec Str) (saw : Bool),
      i.val ≤ f.values.val.length → f.values.val.length - i.val = k →
      paths.val.length ≤ i.val * 268435456 →
      ∃ n out, n ≤ k + 1 ∧
        Runs (fun (s : request.Message × alloc.vec.Vec Str × Bool × Std.Usize) =>
          request.mask_from_field_loop.body f s.1 s.2.1 s.2.2.1 s.2.2.2)
          (m, paths, saw, i) n (.ok out) ∧
        MaskEntriesOf m (f.values.val.drop i.val) saw paths.val out.2 out.1.val := by
  intro k
  induction k with
  | zero =>
    intro i paths saw hi hk _
    have not_lt : ¬ i < f.values.len := by change ¬ i.val < f.values.len.val; rw [f.values.len_val]; omega
    refine ⟨1, (paths, saw), Nat.le_refl _, .done ?_, by rw [List.drop_eq_nil_of_le (by omega)]; exact .nil⟩
    simp only [request.mask_from_field_loop.body, ite_eq_right not_lt]
  | succ k ih =>
    intro i paths saw hi hk hlen
    have lt : i.val < f.values.val.length := by omega
    have i_lt : i < f.values.len := by change i.val < f.values.len.val; rw [f.values.len_val]; exact lt
    have atI : f.values.val[i.val]? = some f.values.val[i.val] := List.getElem?_eq_getElem lt
    have i1_room : i.val + 1 < UScalarTy.Usize.size := by have := f.values.bound; omega
    have inc : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok ⟨i.val + 1, i1_room⟩ :=
      UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) i1_room
    have hfew := held.few
    have hbig := BindingReads.big
    cases hv : f.values.val[i.val] with
    | Word w =>
      have step : request.mask_from_field_loop.body f m paths saw i =
          .ok (.cont (m, paths, saw, ⟨i.val + 1, i1_room⟩)) := by
        simp only [request.mask_from_field_loop.body, ite_eq_left i_lt,
          SchemaRules.index_known atI, hv, bind_ok, inc]
      obtain ⟨n, out, hn, hrun, htail⟩ := ih ⟨i.val + 1, i1_room⟩ paths saw
        (by change i.val + 1 ≤ _; omega) (by change f.values.val.length - (i.val + 1) = k; omega)
        (Nat.le_trans hlen (Nat.mul_le_mul_right 268435456 (Nat.le_succ i.val)))
      refine ⟨n + 1, out, Nat.succ_le_succ hn, .cont step hrun, ?_⟩
      rw [List.drop_eq_getElem_cons lt, hv]; exact .word htail
    | Bytes b =>
      have step : request.mask_from_field_loop.body f m paths saw i =
          .ok (.cont (m, paths, saw, ⟨i.val + 1, i1_room⟩)) := by
        simp only [request.mask_from_field_loop.body, ite_eq_left i_lt,
          SchemaRules.index_known atI, hv, bind_ok, inc]
      obtain ⟨n, out, hn, hrun, htail⟩ := ih ⟨i.val + 1, i1_room⟩ paths saw
        (by change i.val + 1 ≤ _; omega) (by change f.values.val.length - (i.val + 1) = k; omega)
        (Nat.le_trans hlen (Nat.mul_le_mul_right 268435456 (Nat.le_succ i.val)))
      refine ⟨n + 1, out, Nat.succ_le_succ hn, .cont step hrun, ?_⟩
      rw [List.drop_eq_getElem_cons lt, hv]; exact .bytes htail
    | Message id =>
      have hunder : Under m id := held.under id (List.mem_of_getElem? (hv ▸ atI))
      have hin : id.val < m.rows.val.length := hunder.inside sound
      have atId : m.rows.val[id.val]? = some m.rows.val[id.val] := List.getElem?_eq_getElem hin
      have hroom : paths.val.length + 268435456 < UScalarTy.Usize.size := by omega
      obtain ⟨paths1, happ, hmask, hlen1⟩ := append_mask_paths_runs m.rows.val[id.val] paths
        (sound.light atId hunder) hroom
      have step : request.mask_from_field_loop.body f m paths saw i =
          .ok (.cont (m, paths1, true, ⟨i.val + 1, i1_room⟩)) := by
        simp only [request.mask_from_field_loop.body, ite_eq_left i_lt,
          SchemaRules.index_known atI, hv, bind_ok, SchemaRules.index_known atId, happ, inc]
      obtain ⟨n, out, hn, hrun, htail⟩ := ih ⟨i.val + 1, i1_room⟩ paths1 true
        (by change i.val + 1 ≤ _; omega) (by change f.values.val.length - (i.val + 1) = k; omega)
        (by change paths1.val.length ≤ (i.val + 1) * 268435456; rw [Nat.add_mul]; omega)
      refine ⟨n + 1, out, Nat.succ_le_succ hn, .cont step hrun, ?_⟩
      rw [List.drop_eq_getElem_cons lt, hv]; exact .msg atId hmask htail

theorem mask_from_field_exact (m : request.Message) (f : request.Field)
    (sound : Sound m) (held : Held m f) :
    Gives Eq (request.mask_from_field m f) (MaskFromFieldOf m f) := by
  refine of_total ?_ (fun _ _ => MaskFromFieldOf.unique)
  obtain ⟨n, ⟨paths, saw⟩, hn, hrun, hentries⟩ := mask_from_field_loop_runs m f sound held
    f.values.val.length ⟨0, by decide⟩ (alloc.vec.Vec.new Str) false (Nat.zero_le _) (by simp) (by simp)
  have budget : n ≤ LoopBound.steps (m, alloc.vec.Vec.new Str, false, (⟨0, by decide⟩ : Std.Usize)) := by
    simp only [LoopBound.steps]
    have := f.values.bound
    omega
  have call : request.mask_from_field_loop m f (alloc.vec.Vec.new Str) false ⟨0, by decide⟩ =
      .ok (paths, saw) := hrun.iterate_eq budget
  unfold request.mask_from_field
  rw [call, bind_ok]
  cases saw with
  | true => exact ⟨some paths, rfl, paths.val, true, by simpa using hentries, rfl⟩
  | false => exact ⟨none, rfl, paths.val, false, by simpa using hentries, rfl⟩

theorem mask_from_field_short {m : request.Message} {f : request.Field} {p : alloc.vec.Vec Str}
    (sound : Sound m) (held : Held m f) (h : MaskFromFieldOf m f (some p)) :
    GuardsTotal.Short p.val := by
  obtain ⟨o, hrun, hpaths⟩ := Triple.total (BindingReads.mask_from_field_spec m f) ⟨sound, held⟩
  have hlaw := (mask_from_field_exact m f sound held).iff o |>.mp hrun
  cases (MaskFromFieldOf.unique h hlaw)
  exact paths_short (hpaths p rfl)

/-! ## Hoisted names, `header_bool`, `hoisted_mask`, `item_child_mask`, `item_child_allow_missing` -/

theorem has_hoisted_name_exact (names : Slice Str) (target : Slice Std.U8) :
    Gives Eq (request.has_hoisted_name names target)
      (fun b => b = true ↔ ∃ s ∈ names.val, s.bytes = target) := by
  have walk : ∀ (k : Nat) (i : Std.Usize), i.val ≤ names.val.length → names.val.length - i.val = k →
      ∃ n b, n ≤ k + 1 ∧
        Runs (request.has_hoisted_name_loop.body names target) i n (.ok b) ∧
        (b = true ↔ ∃ s ∈ names.val.drop i.val, s.bytes = target) := by
    intro k
    induction k with
    | zero =>
      intro i hi hk
      have not_lt : ¬ i < names.len := by change ¬ i.val < names.len.val; rw [names.len_val]; omega
      refine ⟨1, false, Nat.le_refl _, .done ?_, by rw [List.drop_eq_nil_of_le (by omega)]; simp⟩
      simp only [request.has_hoisted_name_loop.body, ite_eq_right not_lt]
    | succ k ih =>
      intro i hi hk
      have lt : i.val < names.val.length := by omega
      have i_lt : i < names.len := by change i.val < names.len.val; rw [names.len_val]; exact lt
      have atI : names.val[i.val]? = some names.val[i.val] := List.getElem?_eq_getElem lt
      have heq := bytes_eq_eval names.val[i.val].bytes target
      by_cases eq : names.val[i.val].bytes = target
      · have step : request.has_hoisted_name_loop.body names target i = .ok (.done true) := by
          simp only [request.has_hoisted_name_loop.body, ite_eq_left i_lt,
            Slice.index_usize_of_lt names i lt, bind_ok, show alloc.string.String.as_bytes _ = .ok _ from rfl]
          rw [eq, bytes_eq_eval target target]
          simp
        refine ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done step, ?_⟩
        rw [List.drop_eq_getElem_cons lt]
        exact ⟨fun _ => ⟨names.val[i.val], List.mem_cons_self, eq⟩, fun _ => rfl⟩
      · have i1_room : i.val + 1 < UScalarTy.Usize.size := by have := names.bound; omega
        have inc : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok ⟨i.val + 1, i1_room⟩ :=
          UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) i1_room
        have step : request.has_hoisted_name_loop.body names target i = .ok (.cont ⟨i.val + 1, i1_room⟩) := by
          simp only [request.has_hoisted_name_loop.body, ite_eq_left i_lt,
            Slice.index_usize_of_lt names i lt, bind_ok, show alloc.string.String.as_bytes _ = .ok _ from rfl,
            heq, eq, decide_false, Bool.false_eq_true, ite_false, inc]
        obtain ⟨n, b, hn, hrun, hiff⟩ := ih ⟨i.val + 1, i1_room⟩ (by change i.val + 1 ≤ _; omega)
          (by change names.val.length - (i.val + 1) = k; omega)
        refine ⟨n + 1, b, Nat.succ_le_succ hn, .cont step hrun, ?_⟩
        rw [List.drop_eq_getElem_cons lt, hiff]
        exact ⟨fun ⟨s, hs, e⟩ => ⟨s, List.mem_cons_of_mem _ hs, e⟩,
          fun ⟨s, hs, e⟩ => by rcases List.mem_cons.mp hs with rfl | hs; exact (eq e).elim; exact ⟨s, hs, e⟩⟩
  obtain ⟨n, b, hn, hrun, hiff⟩ := walk names.val.length ⟨0, by decide⟩ (Nat.zero_le _) (by simp)
  have budget : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    simp only [LoopBound.steps]; have := names.bound; omega
  have call : request.has_hoisted_name_loop names target ⟨0, by decide⟩ = .ok b := hrun.iterate_eq budget
  exact of_total ⟨b, call, by simpa using hiff⟩ fun x y hx hy => Bool.eq_iff_iff.mpr (hx.trans hy.symm)

def IsHoisted (d : descriptor.Method) (target : List Std.U8) : Prop :=
  ∃ batch, d.batch = some batch ∧ ∃ s ∈ batch.hoisted.val, s.bytes.val = target

theorem is_hoisted_exact (d : descriptor.Method) (target : Slice Std.U8) :
    Gives Eq (request.is_hoisted d target) (fun b => b = true ↔ IsHoisted d target.val) := by
  have hrun : ∃ b, request.is_hoisted d target = .ok b ∧ (b = true ↔ IsHoisted d target.val) := by
    unfold request.is_hoisted IsHoisted
    cases hb : d.batch with
    | none => exact ⟨false, rfl, by simp⟩
    | some batch =>
      obtain ⟨b, _, hr, rfl, hlaw⟩ := has_hoisted_name_exact batch.hoisted.deref target
      refine ⟨b, hr, ((hlaw b).mpr rfl).trans ?_⟩
      simp only [Option.some.injEq, exists_eq_left', alloc.vec.Vec.deref_eq]
      exact ⟨fun ⟨s, hs, eq⟩ => ⟨s, hs, congrArg Slice.val eq⟩,
        fun ⟨s, hs, eq⟩ => ⟨s, hs, Slice.val_inj eq⟩⟩
  obtain ⟨b, hr, hiff⟩ := hrun
  exact of_total ⟨b, hr, hiff⟩ fun x y hx hy => Bool.eq_iff_iff.mpr (hx.trans hy.symm)

def FieldBoolOf (f : Option request.Field) (out : Option Bool) : Prop :=
  match f with
  | some fld =>
    match fld.values.val with
    | [.Word w] => out = some (decide (w.val ≠ 0))
    | _ => out = none
  | none => out = none

private theorem field_bool_unique {f : Option request.Field} {a b : Option Bool}
    (h : FieldBoolOf f a) (j : FieldBoolOf f b) : a = b := by
  cases f with
  | none => exact h.trans j.symm
  | some fld =>
    cases hv : fld.values.val with
    | nil => exact (by simpa [FieldBoolOf, hv] using h : a = none).trans (by simpa [FieldBoolOf, hv] using j : b = none).symm
    | cons v vs =>
      cases vs with
      | cons _ _ => exact (by simpa [FieldBoolOf, hv] using h : a = none).trans (by simpa [FieldBoolOf, hv] using j : b = none).symm
      | nil =>
        cases v with
        | Bytes _ | Message _ =>
          exact (by simpa [FieldBoolOf, hv] using h : a = none).trans (by simpa [FieldBoolOf, hv] using j : b = none).symm
        | Word w =>
          exact (by simpa [FieldBoolOf, hv] using h : a = some (decide (w.val ≠ 0))).trans
            (by simpa [FieldBoolOf, hv] using j : b = some (decide (w.val ≠ 0))).symm

private theorem header_bool_body (r : request.Row) (name : Slice Std.U8) :
    ∃ out, (do
      let o ← request.Row.field r name
      match o with
      | none => Result.ok none
      | some v =>
        let i := alloc.vec.Vec.len v.values
        if i != (⟨1, by decide⟩ : Std.Usize) then Result.ok none
        else
          let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Value) v.values ⟨0, by decide⟩
          match x with
          | .Bytes _ => Result.ok none
          | .Word w => Result.ok (some (w != (⟨0, by decide⟩ : Std.U64)))
          | .Message _ => Result.ok none) = .ok out ∧
      FieldBoolOf (named r name.val) out := by
  obtain ⟨o, hfind, hspec⟩ := Triple.total (field_spec r name) trivial
  rw [hfind, bind_ok]; subst o
  cases hf : named r name.val with
  | none => exact ⟨none, rfl, rfl⟩
  | some fld =>
    by_cases one : fld.values.val.length = 1
    · obtain ⟨v, hv⟩ : ∃ v, fld.values.val = [v] := by
        rcases h : fld.values.val with _ | ⟨v, _ | ⟨w, rs⟩⟩ <;> simp_all
      have len_eq : fld.values.len = ⟨1, by decide⟩ := UScalar.val_inj (fld.values.len_val.trans one)
      have at0 : fld.values.val[(⟨0, by decide⟩ : Std.Usize).val]? = some v := by rw [hv]; rfl
      simp only [len_eq, bne_self_eq_false, Bool.false_eq_true, ite_false, SchemaRules.index_known at0, bind_ok]
      cases v with
      | Bytes _ | Message _ => exact ⟨none, rfl, by simp [FieldBoolOf, hv]⟩
      | Word w =>
        have hnz : (w != (⟨0, by decide⟩ : Std.U64)) = decide (w.val ≠ 0) := by
          by_cases hz : w.val = 0
          · have : w = ⟨0, by decide⟩ := UScalar.val_inj hz
            subst this; rfl
          · have : w ≠ ⟨0, by decide⟩ := fun e => hz (congrArg UScalar.val e)
            simp [bne_iff_ne.mpr this, hz]
        exact ⟨some (w != ⟨0, by decide⟩), rfl, by simp [FieldBoolOf, hv, hnz]⟩
    · have ne : fld.values.len ≠ ⟨1, by decide⟩ :=
        fun e => one (fld.values.len_val.symm.trans (congrArg UScalar.val e))
      refine ⟨none, by simp [bne_iff_ne.mpr ne], ?_⟩
      unfold FieldBoolOf
      dsimp only
      split
      · rename_i w eq; exact (one (by rw [eq]; rfl)).elim
      · rfl

theorem header_bool_exact (m : request.Message) (tree : Tree m) (name : Slice Std.U8) :
    Gives Eq (request.header_bool m name)
      (FieldBoolOf (m.rows.val[0]?.bind (fun r => named r name.val))) := by
  refine of_total ?_ (fun _ _ => field_bool_unique)
  have atRow : m.rows.val[(⟨0, by decide⟩ : Std.Usize).val]? = some (m.rows.val[0]'tree.root) :=
    List.getElem?_eq_getElem tree.root
  unfold request.header_bool
  rw [SchemaRules.index_known atRow, bind_ok]
  obtain ⟨out, hrun, hfb⟩ := header_bool_body (m.rows.val[0]'tree.root) name
  exact ⟨out, hrun, by simpa [show m.rows.val[0]? = some (m.rows.val[0]'tree.root) from atRow] using hfb⟩

def HoistedMaskOf (m : request.Message) (d : descriptor.Method) (out : Option (alloc.vec.Vec Str)) : Prop :=
  Pick (IsHoisted d (pb%"update_mask").bytes.val)
    (fun o => match m.rows.val[0]?.bind (fun r => named r (pb%"update_mask").bytes.val) with
      | none => o = none
      | some f => MaskFromFieldOf m f o)
    (· = none) out

private theorem hoisted_mask_unique {m d a b}
    (h : HoistedMaskOf m d a) (j : HoistedMaskOf m d b) : a = b := by
  unfold HoistedMaskOf at h j
  by_cases hc : IsHoisted d (pb%"update_mask").bytes.val
  · rw [pick_true hc] at h j
    cases hf : m.rows.val[0]?.bind (fun r => named r (pb%"update_mask").bytes.val) with
    | none => rw [hf] at h j; exact h.trans j.symm
    | some f => rw [hf] at h j; exact MaskFromFieldOf.unique h j
  · rw [pick_false hc] at h j; exact h.trans j.symm

theorem hoisted_mask_exact (m : request.Message) (d : descriptor.Method) (sound : Sound m) :
    Gives Eq (request.hoisted_mask m d) (HoistedMaskOf m d) := by
  refine of_total ?_ (fun _ _ => hoisted_mask_unique)
  unfold request.hoisted_mask
  simp only [lift, bind_ok]
  obtain ⟨b, _, hb_run, rfl, hb_law⟩ := is_hoisted_exact d
    (Array.to_slice (Array.make (⟨11, by decide⟩ : Std.Usize)
      [(⟨117, by decide⟩ : Std.U8), (⟨112, by decide⟩ : Std.U8), (⟨100, by decide⟩ : Std.U8),
       (⟨97, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8),
       (⟨95, by decide⟩ : Std.U8), (⟨109, by decide⟩ : Std.U8), (⟨97, by decide⟩ : Std.U8),
       (⟨115, by decide⟩ : Std.U8), (⟨107, by decide⟩ : Std.U8)]))
  have hb := (hb_law b).mpr rfl
  have hval : (Array.to_slice (Array.make (⟨11, by decide⟩ : Std.Usize)
      [(⟨117, by decide⟩ : Std.U8), (⟨112, by decide⟩ : Std.U8), (⟨100, by decide⟩ : Std.U8),
       (⟨97, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8),
       (⟨95, by decide⟩ : Std.U8), (⟨109, by decide⟩ : Std.U8), (⟨97, by decide⟩ : Std.U8),
       (⟨115, by decide⟩ : Std.U8), (⟨107, by decide⟩ : Std.U8)])).val =
      (pb%"update_mask").bytes.val := rfl
  rw [hval] at hb
  rw [hb_run, bind_ok]
  cases b with
  | false =>
    have hno : ¬ IsHoisted d (pb%"update_mask").bytes.val := mt hb.mpr Bool.false_ne_true
    exact ⟨none, rfl, .inr ⟨hno, rfl⟩⟩
  | true =>
    have hyes : IsHoisted d (pb%"update_mask").bytes.val := hb.mp rfl
    let row := m.rows.val[0]'sound.tree.root
    have atRow : m.rows.val[(⟨0, by decide⟩ : Std.Usize).val]? = some row :=
      List.getElem?_eq_getElem sound.tree.root
    have at0 : m.rows.val[0]? = some row := atRow
    rw [SchemaRules.index_known atRow, bind_ok]
    obtain ⟨o, hfind, hspec⟩ := Triple.total (field_spec row
      (Array.to_slice (Array.make (⟨11, by decide⟩ : Std.Usize)
        [(⟨117, by decide⟩ : Std.U8), (⟨112, by decide⟩ : Std.U8), (⟨100, by decide⟩ : Std.U8),
         (⟨97, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8),
         (⟨95, by decide⟩ : Std.U8), (⟨109, by decide⟩ : Std.U8), (⟨97, by decide⟩ : Std.U8),
         (⟨115, by decide⟩ : Std.U8), (⟨107, by decide⟩ : Std.U8)]))) trivial
    rw [hfind, bind_ok]; rw [hval] at hspec; subst o
    cases hf : named row (pb%"update_mask").bytes.val with
    | none => exact ⟨none, rfl, .inl ⟨hyes, by simp [at0, hf]⟩⟩
    | some fld =>
      have held := sound.get_root at0 hf
      obtain ⟨out, _, hrun, rfl, hlaw⟩ := mask_from_field_exact m fld sound held
      exact ⟨out, hrun, .inl ⟨hyes, by simpa [at0, hf] using (hlaw out).mpr rfl⟩⟩

theorem hoisted_mask_short {m d p} (sound : Sound m) (h : HoistedMaskOf m d (some p)) :
    GuardsTotal.Short p.val := by
  unfold HoistedMaskOf at h
  rcases h with ⟨_, rest⟩ | ⟨_, nope⟩
  · cases at0 : m.rows.val[0]? with
    | none => simp [at0] at rest
    | some row =>
      cases hf : named row (pb%"update_mask").bytes.val with
      | none => simp [at0, hf] at rest
      | some fld =>
        simp only [at0, hf, Option.bind_some] at rest
        exact mask_from_field_short sound (sound.get_root at0 hf) rest
  · cases nope

def ItemChildMaskOf (m : request.Message) (container : Str) (index : Std.Usize)
    (out : Option (alloc.vec.Vec Str)) : Prop :=
  ∃ rowOpt, ItemAt m container index rowOpt ∧
    match rowOpt.bind (fun r => m.rows.val[r.val]?.bind (fun rec => named rec (pb%"update_mask").bytes.val)) with
    | none => out = none
    | some fld => MaskFromFieldOf m fld out

private theorem item_child_mask_unique {m container index a b}
    (h : ItemChildMaskOf m container index a) (j : ItemChildMaskOf m container index b) : a = b := by
  obtain ⟨ra, hra, ha⟩ := h
  obtain ⟨rb, hrb, hb⟩ := j
  obtain ⟨sa, ⟨la, hla, ca⟩, ea⟩ := hra
  obtain ⟨sb, ⟨lb, hlb, cb⟩, eb⟩ := hrb
  cases labels_unique hla hlb
  cases ca.unique cb
  cases ea.trans eb.symm
  cases hf : ra.bind (fun r => m.rows.val[r.val]?.bind (fun rec => named rec (pb%"update_mask").bytes.val)) with
  | none => rw [hf] at ha hb; exact ha.trans hb.symm
  | some fld => rw [hf] at ha hb; exact MaskFromFieldOf.unique ha hb

theorem item_child_mask_exact (m : request.Message) (sound : Sound m) (container : Str) (index : Std.Usize)
    (valid : Utf8Valid container.bytes.val) (room : container.bytes.val.length + 2 < UScalarTy.Usize.size) :
    Gives Eq (request.item_child_mask m container index) (ItemChildMaskOf m container index) := by
  refine of_total ?_ (fun _ _ => item_child_mask_unique)
  obtain ⟨ro, _, hro_run, rfl, hro_law⟩ := Binder.item_at m sound.tree container index valid room
  have hro := (hro_law ro).mpr rfl
  unfold request.item_child_mask
  rw [hro_run, bind_ok]
  cases ro with
  | none => exact ⟨none, rfl, none, hro, rfl⟩
  | some r =>
    have hunder := ItemAt.under hro
    have hin : r.val < m.rows.val.length := hunder.inside sound
    have atR : m.rows.val[r.val]? = some m.rows.val[r.val] := List.getElem?_eq_getElem hin
    simp only [SchemaRules.index_known atR, lift, bind_ok]
    obtain ⟨o, hfind, hspec⟩ := Triple.total (field_spec m.rows.val[r.val]
      (Array.to_slice (Array.make (⟨11, by decide⟩ : Std.Usize)
        [(⟨117, by decide⟩ : Std.U8), (⟨112, by decide⟩ : Std.U8), (⟨100, by decide⟩ : Std.U8),
         (⟨97, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8),
         (⟨95, by decide⟩ : Std.U8), (⟨109, by decide⟩ : Std.U8), (⟨97, by decide⟩ : Std.U8),
         (⟨115, by decide⟩ : Std.U8), (⟨107, by decide⟩ : Std.U8)]))) trivial
    rw [hfind, bind_ok]
    have hval : (Array.to_slice (Array.make (⟨11, by decide⟩ : Std.Usize)
        [(⟨117, by decide⟩ : Std.U8), (⟨112, by decide⟩ : Std.U8), (⟨100, by decide⟩ : Std.U8),
         (⟨97, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8),
         (⟨95, by decide⟩ : Std.U8), (⟨109, by decide⟩ : Std.U8), (⟨97, by decide⟩ : Std.U8),
         (⟨115, by decide⟩ : Std.U8), (⟨107, by decide⟩ : Std.U8)])).val =
        (pb%"update_mask").bytes.val := rfl
    rw [hval] at hspec; subst o
    cases hf : named m.rows.val[r.val] (pb%"update_mask").bytes.val with
    | none => exact ⟨none, rfl, some r, hro, by simp [atR, hf]⟩
    | some fld =>
      have held := sound.get atR hf hunder
      obtain ⟨out, _, hrun, rfl, hlaw⟩ := mask_from_field_exact m fld sound held
      exact ⟨out, hrun, some r, hro, by simpa [atR, hf] using (hlaw out).mpr rfl⟩

theorem item_child_mask_short {m container index p} (sound : Sound m)
    (h : ItemChildMaskOf m container index (some p)) : GuardsTotal.Short p.val := by
  obtain ⟨ro, hro, rest⟩ := h
  cases ro with
  | none => cases rest
  | some r =>
    have hunder := ItemAt.under hro
    cases atR : m.rows.val[r.val]? with
    | none => simp [atR] at rest
    | some rec =>
      cases hf : named rec (pb%"update_mask").bytes.val with
      | none => simp [atR, hf] at rest
      | some fld =>
        simp only [atR, hf, Option.bind_some] at rest
        exact mask_from_field_short sound (sound.get atR hf hunder) rest

def ItemChildAllowMissingOf (m : request.Message) (container : Str) (index : Std.Usize)
    (out : Option Bool) : Prop :=
  ∃ rowOpt, ItemAt m container index rowOpt ∧
    FieldBoolOf (rowOpt.bind fun r => m.rows.val[r.val]?.bind fun rec => named rec (pb%"allow_missing").bytes.val) out

private theorem item_child_am_unique {m container index a b}
    (h : ItemChildAllowMissingOf m container index a) (j : ItemChildAllowMissingOf m container index b) : a = b := by
  obtain ⟨ra, hra, ha⟩ := h
  obtain ⟨rb, hrb, hb⟩ := j
  obtain ⟨sa, ⟨la, hla, ca⟩, ea⟩ := hra
  obtain ⟨sb, ⟨lb, hlb, cb⟩, eb⟩ := hrb
  cases labels_unique hla hlb
  cases ca.unique cb
  cases ea.trans eb.symm
  exact field_bool_unique ha hb

theorem item_child_allow_missing_exact (m : request.Message) (sound : Sound m) (container : Str) (index : Std.Usize)
    (valid : Utf8Valid container.bytes.val) (room : container.bytes.val.length + 2 < UScalarTy.Usize.size) :
    Gives Eq (request.item_child_allow_missing m container index)
      (ItemChildAllowMissingOf m container index) := by
  refine of_total ?_ (fun _ _ => item_child_am_unique)
  obtain ⟨ro, _, hro_run, rfl, hro_law⟩ := Binder.item_at m sound.tree container index valid room
  have hro := (hro_law ro).mpr rfl
  unfold request.item_child_allow_missing
  rw [hro_run, bind_ok]
  cases ro with
  | none => exact ⟨none, rfl, none, hro, rfl⟩
  | some r =>
    have hin : r.val < m.rows.val.length := (ItemAt.under hro).inside sound
    have atR : m.rows.val[r.val]? = some m.rows.val[r.val] := List.getElem?_eq_getElem hin
    simp only [SchemaRules.index_known atR, lift, bind_ok]
    obtain ⟨out, hrun, hfb⟩ := header_bool_body m.rows.val[r.val]
      (Array.to_slice (Array.make (⟨13, by decide⟩ : Std.Usize)
        [(⟨97, by decide⟩ : Std.U8), (⟨108, by decide⟩ : Std.U8), (⟨108, by decide⟩ : Std.U8),
         (⟨111, by decide⟩ : Std.U8), (⟨119, by decide⟩ : Std.U8), (⟨95, by decide⟩ : Std.U8),
         (⟨109, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8),
         (⟨115, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨110, by decide⟩ : Std.U8),
         (⟨103, by decide⟩ : Std.U8)]))
    have hval : (Array.to_slice (Array.make (⟨13, by decide⟩ : Std.Usize)
        [(⟨97, by decide⟩ : Std.U8), (⟨108, by decide⟩ : Std.U8), (⟨108, by decide⟩ : Std.U8),
         (⟨111, by decide⟩ : Std.U8), (⟨119, by decide⟩ : Std.U8), (⟨95, by decide⟩ : Std.U8),
         (⟨109, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8),
         (⟨115, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨110, by decide⟩ : Std.U8),
         (⟨103, by decide⟩ : Std.U8)])).val = (pb%"allow_missing").bytes.val := rfl
    rw [hval] at hfb
    exact ⟨out, hrun, some r, hro, by simpa [atR] using hfb⟩

/-! ## `writer_masks` and `writer_upsert` -/

def WriterMasksOf (m : request.Message) (d : descriptor.Method) (w : descriptor.Writer) (i : Std.Usize)
    (out : alloc.vec.Vec (alloc.vec.Vec Str)) : Prop :=
  ∃ own hoisted,
    (if w.binding.per_item then
      ∃ c, WriterContainerOf w.body c ∧ ItemChildMaskOf m c i own
    else
      match m.rows.val[0]?.bind (fun r => named r (pb%"update_mask").bytes.val) with
      | none => own = none
      | some fld => MaskFromFieldOf m fld own) ∧
    HoistedMaskOf m d hoisted ∧
    out.val = own.toList ++ hoisted.toList

private theorem writer_masks_unique {m d w i a b}
    (h : WriterMasksOf m d w i a) (j : WriterMasksOf m d w i b) : a = b := by
  obtain ⟨oa, ha1, hown_a, hho_a, eqa⟩ := h
  obtain ⟨ob, hb1, hown_b, hho_b, eqb⟩ := j
  have hoa : oa = ob := by
    by_cases hp : w.binding.per_item = true
    · rw [ite_eq_left hp] at hown_a hown_b
      obtain ⟨ca, hca, hia⟩ := hown_a
      obtain ⟨cb, hcb, hib⟩ := hown_b
      cases hca.unique hcb
      exact item_child_mask_unique hia hib
    · rw [ite_eq_right hp] at hown_a hown_b
      cases hf : m.rows.val[0]?.bind (fun r => named r (pb%"update_mask").bytes.val) with
      | none => rw [hf] at hown_a hown_b; exact hown_a.trans hown_b.symm
      | some fld => rw [hf] at hown_a hown_b; exact MaskFromFieldOf.unique hown_a hown_b
  cases hoa
  cases hoisted_mask_unique hho_a hho_b
  exact Slice.val_inj (eqa.trans eqb.symm)

theorem writer_masks_exact (m : request.Message) (d : descriptor.Method) (w : descriptor.Writer) (i : Std.Usize)
    (sound : Sound m)
    (bodyValid : Utf8Valid w.body.bytes.val)
    (bodyRoom : w.body.bytes.val.length + 10 < UScalarTy.Usize.size) :
    Gives Eq (request.writer_masks m d w i) (WriterMasksOf m d w i) := by
  refine of_total ?_ (fun _ _ => writer_masks_unique)
  unfold request.writer_masks
  have finish : ∀ (own : Option (alloc.vec.Vec Str)),
      (if w.binding.per_item then
        ∃ c, WriterContainerOf w.body c ∧ ItemChildMaskOf m c i own
      else
        match m.rows.val[0]?.bind (fun r => named r (pb%"update_mask").bytes.val) with
        | none => own = none
        | some fld => MaskFromFieldOf m fld own) →
      ∃ out, (do
        match own with
        | none =>
          let o ← request.hoisted_mask m d
          match o with
          | none => Result.ok (alloc.vec.Vec.new (alloc.vec.Vec alloc.string.String))
          | some mask => alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec alloc.string.String)) mask
        | some ownMask =>
          let masks1 ← alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec alloc.string.String)) ownMask
          let o ← request.hoisted_mask m d
          match o with
          | none => Result.ok masks1
          | some mask => alloc.vec.Vec.push masks1 mask) = .ok out ∧
      WriterMasksOf m d w i out := by
    intro own hown
    obtain ⟨hoisted, _, hho_run, rfl, hho_law⟩ := hoisted_mask_exact m d sound
    have hho := (hho_law hoisted).mpr rfl
    cases own with
    | none =>
      dsimp only
      rw [hho_run, bind_ok]
      cases hoisted with
      | none => exact ⟨alloc.vec.Vec.new _, rfl, none, none, hown, hho, rfl⟩
      | some mask =>
        obtain ⟨out, hpush, hout⟩ := Triple.total (Triple.push_spec (alloc.vec.Vec.new _) mask) (by decide)
        exact ⟨out, hpush, none, some mask, hown, hho, by simpa using hout⟩
    | some ownMask =>
      obtain ⟨masks1, hp1, hm1⟩ := Triple.total (Triple.push_spec (alloc.vec.Vec.new _) ownMask) (by decide)
      dsimp only
      rw [hp1, bind_ok, hho_run, bind_ok]
      cases hoisted with
      | none => exact ⟨masks1, rfl, some ownMask, none, hown, hho, by simpa using hm1⟩
      | some mask =>
        have hlen : masks1.val.length = 1 := by simp [hm1]
        obtain ⟨out, hp2, hout⟩ := Triple.total (Triple.push_spec masks1 mask) (by omega)
        exact ⟨out, hp2, some ownMask, some mask, hown, hho, by simp [hout, hm1]⟩
  by_cases hp : w.binding.per_item = true
  · obtain ⟨c, _, hc_run, rfl, hc_law⟩ := writer_container_exact w.body
    have hc := (hc_law c).mpr rfl
    have ⟨cv, cl⟩ := hc.input bodyValid
    obtain ⟨own, _, hown_run, rfl, hown_law⟩ :=
      item_child_mask_exact m sound c i cv (by omega)
    have hown : if w.binding.per_item then ∃ c', WriterContainerOf w.body c' ∧ ItemChildMaskOf m c' i own
        else match m.rows.val[0]?.bind (fun r => named r (pb%"update_mask").bytes.val) with
          | none => own = none | some fld => MaskFromFieldOf m fld own := by
      rw [ite_eq_left hp]; exact ⟨c, hc, (hown_law own).mpr rfl⟩
    obtain ⟨out, hout_run, hout⟩ := finish own hown
    refine ⟨out, ?_, hout⟩
    simp only [hp, ite_true, hc_run, hown_run, bind_ok]
    cases own with
    | none => exact hout_run
    | some _ => exact hout_run
  · let row := m.rows.val[0]'sound.tree.root
    have atRow : m.rows.val[(⟨0, by decide⟩ : Std.Usize).val]? = some row :=
      List.getElem?_eq_getElem sound.tree.root
    have at0 : m.rows.val[0]? = some row := atRow
    obtain ⟨o, hfind, hspec⟩ := Triple.total (field_spec row
      (Array.to_slice (Array.make (⟨11, by decide⟩ : Std.Usize)
        [(⟨117, by decide⟩ : Std.U8), (⟨112, by decide⟩ : Std.U8), (⟨100, by decide⟩ : Std.U8),
         (⟨97, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8),
         (⟨95, by decide⟩ : Std.U8), (⟨109, by decide⟩ : Std.U8), (⟨97, by decide⟩ : Std.U8),
         (⟨115, by decide⟩ : Std.U8), (⟨107, by decide⟩ : Std.U8)]))) trivial
    have hval : (Array.to_slice (Array.make (⟨11, by decide⟩ : Std.Usize)
        [(⟨117, by decide⟩ : Std.U8), (⟨112, by decide⟩ : Std.U8), (⟨100, by decide⟩ : Std.U8),
         (⟨97, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8),
         (⟨95, by decide⟩ : Std.U8), (⟨109, by decide⟩ : Std.U8), (⟨97, by decide⟩ : Std.U8),
         (⟨115, by decide⟩ : Std.U8), (⟨107, by decide⟩ : Std.U8)])).val =
        (pb%"update_mask").bytes.val := rfl
    rw [hval] at hspec; subst o
    cases hf : named row (pb%"update_mask").bytes.val with
    | none =>
      have hown : if w.binding.per_item then ∃ c', WriterContainerOf w.body c' ∧ ItemChildMaskOf m c' i none
          else match m.rows.val[0]?.bind (fun r => named r (pb%"update_mask").bytes.val) with
            | none => (none : Option (alloc.vec.Vec Str)) = none
            | some fld => MaskFromFieldOf m fld none := by
        rw [ite_eq_right hp]; simp [at0, hf]
      obtain ⟨out, hout_run, hout⟩ := finish none hown
      refine ⟨out, ?_, hout⟩
      simp only [hp, Bool.false_eq_true, ite_false, SchemaRules.index_known atRow, lift, hfind, hf, bind_ok]
      exact hout_run
    | some fld =>
      obtain ⟨own, _, hm_run, rfl, hm_law⟩ := mask_from_field_exact m fld sound (sound.get_root at0 hf)
      have hown : if w.binding.per_item then ∃ c', WriterContainerOf w.body c' ∧ ItemChildMaskOf m c' i own
          else match m.rows.val[0]?.bind (fun r => named r (pb%"update_mask").bytes.val) with
            | none => own = none | some fld => MaskFromFieldOf m fld own := by
        rw [ite_eq_right hp]; simpa [at0, hf] using (hm_law own).mpr rfl
      obtain ⟨out, hout_run, hout⟩ := finish own hown
      refine ⟨out, ?_, hout⟩
      simp only [hp, Bool.false_eq_true, ite_false, SchemaRules.index_known atRow, lift, hfind, hf, hm_run, bind_ok]
      cases own with
      | none => exact hout_run
      | some _ => exact hout_run

theorem writer_masks_short {m d w i masks} (sound : Sound m) (h : WriterMasksOf m d w i masks) :
    ∀ mask ∈ masks.val, GuardsTotal.Short mask.val := by
  obtain ⟨own, hoisted, hown, hho, eq⟩ := h
  intro mask hm
  rw [eq] at hm
  rcases List.mem_append.mp hm with h1 | h2
  · cases own with
    | none => cases h1
    | some p =>
      cases List.mem_singleton.mp h1
      by_cases hp : w.binding.per_item = true
      · rw [ite_eq_left hp] at hown
        obtain ⟨_, _, hic⟩ := hown
        exact item_child_mask_short sound hic
      · rw [ite_eq_right hp] at hown
        cases at0 : m.rows.val[0]? with
        | none => simp [at0] at hown
        | some row =>
          cases hf : named row (pb%"update_mask").bytes.val with
          | none => simp [at0, hf] at hown
          | some fld =>
            simp only [at0, hf, Option.bind_some] at hown
            exact mask_from_field_short sound (sound.get_root at0 hf) hown
  · cases hoisted with
    | none => cases h2
    | some p =>
      cases List.mem_singleton.mp h2
      exact hoisted_mask_short sound hho

def WriterUpsertOf (m : request.Message) (d : descriptor.Method) (w : descriptor.Writer) (i : Std.Usize) : Prop :=
  (if w.binding.per_item then
      ∃ c, WriterContainerOf w.body c ∧ ItemChildAllowMissingOf m c i (some true)
    else
      FieldBoolOf (m.rows.val[0]?.bind fun r => named r (pb%"allow_missing").bytes.val) (some true)) ∨
  (IsHoisted d (pb%"allow_missing").bytes.val ∧ Flag m (pb%"allow_missing").bytes.val)

theorem writer_upsert_exact (m : request.Message) (d : descriptor.Method) (w : descriptor.Writer) (i : Std.Usize)
    (sound : Sound m)
    (bodyValid : Utf8Valid w.body.bytes.val)
    (bodyRoom : w.body.bytes.val.length + 10 < UScalarTy.Usize.size) :
    Gives Eq (request.writer_upsert m d w i) (fun b => b = true ↔ WriterUpsertOf m d w i) := by
  have hval_am : (Array.to_slice (Array.make (⟨13, by decide⟩ : Std.Usize)
      [(⟨97, by decide⟩ : Std.U8), (⟨108, by decide⟩ : Std.U8), (⟨108, by decide⟩ : Std.U8),
       (⟨111, by decide⟩ : Std.U8), (⟨119, by decide⟩ : Std.U8), (⟨95, by decide⟩ : Std.U8),
       (⟨109, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8),
       (⟨115, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨110, by decide⟩ : Std.U8),
       (⟨103, by decide⟩ : Std.U8)])).val = (pb%"allow_missing").bytes.val := rfl
  obtain ⟨hho, _, hho_run, rfl, hho_law⟩ := is_hoisted_exact d
    (Array.to_slice (Array.make (⟨13, by decide⟩ : Std.Usize)
      [(⟨97, by decide⟩ : Std.U8), (⟨108, by decide⟩ : Std.U8), (⟨108, by decide⟩ : Std.U8),
       (⟨111, by decide⟩ : Std.U8), (⟨119, by decide⟩ : Std.U8), (⟨95, by decide⟩ : Std.U8),
       (⟨109, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8),
       (⟨115, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨110, by decide⟩ : Std.U8),
       (⟨103, by decide⟩ : Std.U8)]))
  have hho_iff := (hho_law hho).mpr rfl
  obtain ⟨fl, _, hfl_run, rfl, hfl_law⟩ := flag m sound.tree
    (Array.to_slice (Array.make (⟨13, by decide⟩ : Std.Usize)
      [(⟨97, by decide⟩ : Std.U8), (⟨108, by decide⟩ : Std.U8), (⟨108, by decide⟩ : Std.U8),
       (⟨111, by decide⟩ : Std.U8), (⟨119, by decide⟩ : Std.U8), (⟨95, by decide⟩ : Std.U8),
       (⟨109, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8),
       (⟨115, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨110, by decide⟩ : Std.U8),
       (⟨103, by decide⟩ : Std.U8)]))
  have hfl_iff := (hfl_law fl).mpr rfl
  rw [hval_am] at hho_iff hfl_iff
  have finish : ∀ (own : Option Bool),
      (own = some true ↔ if w.binding.per_item then
          ∃ c, WriterContainerOf w.body c ∧ ItemChildAllowMissingOf m c i (some true)
        else
          FieldBoolOf (m.rows.val[0]?.bind fun r => named r (pb%"allow_missing").bytes.val) (some true)) →
      ∃ b, (match own with
        | some true => Result.ok true
        | _ => do
          let s ← lift (Array.to_slice (Array.make (⟨13, by decide⟩ : Std.Usize)
            [(⟨97, by decide⟩ : Std.U8), (⟨108, by decide⟩ : Std.U8), (⟨108, by decide⟩ : Std.U8),
             (⟨111, by decide⟩ : Std.U8), (⟨119, by decide⟩ : Std.U8), (⟨95, by decide⟩ : Std.U8),
             (⟨109, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8),
             (⟨115, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨110, by decide⟩ : Std.U8),
             (⟨103, by decide⟩ : Std.U8)]))
          let b ← request.is_hoisted d s
          if b then do
            let s1 ← lift (Array.to_slice (Array.make (⟨13, by decide⟩ : Std.Usize)
              [(⟨97, by decide⟩ : Std.U8), (⟨108, by decide⟩ : Std.U8), (⟨108, by decide⟩ : Std.U8),
               (⟨111, by decide⟩ : Std.U8), (⟨119, by decide⟩ : Std.U8), (⟨95, by decide⟩ : Std.U8),
               (⟨109, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8),
               (⟨115, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨110, by decide⟩ : Std.U8),
               (⟨103, by decide⟩ : Std.U8)]))
            request.flag m s1
          else Result.ok false) = .ok b ∧
      (b = true ↔ WriterUpsertOf m d w i) := by
    intro own hown
    unfold WriterUpsertOf
    cases own with
    | some b =>
      cases b with
      | true => exact ⟨true, rfl, ⟨fun _ => Or.inl (hown.mp rfl), fun _ => rfl⟩⟩
      | false =>
        refine ⟨hho && fl, ?_, by simp [Bool.and_eq_true, hho_iff, hfl_iff, ← hown]⟩
        simp only [lift, bind_ok, hho_run]
        cases hho with
        | false => rfl
        | true => simp [hfl_run]
    | none =>
      refine ⟨hho && fl, ?_, by simp [Bool.and_eq_true, hho_iff, hfl_iff, ← hown]⟩
      simp only [lift, bind_ok, hho_run]
      cases hho with
      | false => rfl
      | true => simp [hfl_run]
  refine of_total ?_ fun x y hx hy => Bool.eq_iff_iff.mpr (hx.trans hy.symm)
  unfold request.writer_upsert
  by_cases hp : w.binding.per_item = true
  · obtain ⟨c, _, hc_run, rfl, hc_law⟩ := writer_container_exact w.body
    have hc := (hc_law c).mpr rfl
    have ⟨cv, cl⟩ := hc.input bodyValid
    obtain ⟨own, _, ho_run, rfl, ho_law⟩ :=
      item_child_allow_missing_exact m sound c i cv (by omega)
    have ho := (ho_law own).mpr rfl
    have hown : own = some true ↔ if w.binding.per_item then
        ∃ c', WriterContainerOf w.body c' ∧ ItemChildAllowMissingOf m c' i (some true)
      else FieldBoolOf (m.rows.val[0]?.bind fun r => named r (pb%"allow_missing").bytes.val) (some true) := by
      rw [ite_eq_left hp]
      exact ⟨fun eq => ⟨c, hc, eq ▸ ho⟩, fun ⟨c', hc', ho'⟩ => by
        cases hc'.unique hc; exact item_child_am_unique ho ho'⟩
    obtain ⟨b, hb_run, hb_iff⟩ := finish own hown
    refine ⟨b, ?_, hb_iff⟩
    simp only [hp, ite_true, hc_run, ho_run, bind_ok]
    cases own with
    | none => exact hb_run
    | some v => cases v <;> exact hb_run
  · obtain ⟨own, _, ho_run, rfl, ho_law⟩ := header_bool_exact m sound.tree
      (Array.to_slice (Array.make (⟨13, by decide⟩ : Std.Usize)
        [(⟨97, by decide⟩ : Std.U8), (⟨108, by decide⟩ : Std.U8), (⟨108, by decide⟩ : Std.U8),
         (⟨111, by decide⟩ : Std.U8), (⟨119, by decide⟩ : Std.U8), (⟨95, by decide⟩ : Std.U8),
         (⟨109, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8),
         (⟨115, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨110, by decide⟩ : Std.U8),
         (⟨103, by decide⟩ : Std.U8)]))
    have ho := (ho_law own).mpr rfl
    rw [hval_am] at ho
    have hown : own = some true ↔ if w.binding.per_item then
        ∃ c', WriterContainerOf w.body c' ∧ ItemChildAllowMissingOf m c' i (some true)
      else FieldBoolOf (m.rows.val[0]?.bind fun r => named r (pb%"allow_missing").bytes.val) (some true) := by
      rw [ite_eq_right hp]
      exact ⟨fun eq => eq ▸ ho, fun ho' => field_bool_unique ho ho'⟩
    obtain ⟨b, hb_run, hb_iff⟩ := finish own hown
    refine ⟨b, ?_, hb_iff⟩
    simp only [hp, Bool.false_eq_true, ite_false, lift, ho_run, bind_ok]
    cases own with
    | none => exact hb_run
    | some v => cases v <;> exact hb_run

/-! ## `resource_row` -/

def WalkResource (m : request.Message) : List Str → Std.Usize → Option Std.Usize
  | [], cur => some cur
  | seg :: segs, cur =>
    match (m.rows.val[cur.val]?.bind fun r => named r seg.bytes.val).bind FirstChild with
    | none => none
    | some next => WalkResource m segs next

private theorem walk_resource_under {m : request.Message} {segs : List Str} {cur r : Std.Usize}
    (hcur : Under m cur) (h : WalkResource m segs cur = some r) : Under m r := by
  induction segs generalizing cur with
  | nil => simp [WalkResource] at h; subst r; exact hcur
  | cons seg segs ih =>
    unfold WalkResource at h
    cases hstep : (m.rows.val[cur.val]?.bind fun row => named row seg.bytes.val).bind FirstChild with
    | none => simp [hstep] at h
    | some next =>
      simp only [hstep] at h
      obtain ⟨fld, hfld, hfc⟩ := Option.bind_eq_some_iff.mp hstep
      obtain ⟨rec, atRow, atFld⟩ := Option.bind_eq_some_iff.mp hfld
      obtain ⟨val, hv, hch⟩ := Option.bind_eq_some_iff.mp hfc
      have hmem : val ∈ fld.values.val := by
        cases hvs : fld.values.val with
        | nil => simp [hvs] at hv
        | cons v vs => rw [hvs] at hv; cases Option.some.inj hv; simp
      obtain ⟨n, hn⟩ := hcur
      have hto : next ∈ rec.fields.val.flatMap children :=
        List.mem_flatMap.mpr ⟨fld, List.mem_of_find?_eq_some atFld,
          List.mem_filterMap.mpr ⟨val, hmem, hch⟩⟩
      exact ih ⟨n + 1, .step hn atRow hto⟩ h

private theorem walk_resource_loop_runs (m : request.Message) (tree : Tree m) (segs : alloc.vec.Vec Str) :
    ∀ (k : Nat) (cur i : Std.Usize), i.val ≤ segs.val.length → segs.val.length - i.val = k →
      cur.val < m.rows.val.length →
      ∃ n out, n ≤ k + 1 ∧
        Runs (fun (s : Std.Usize × Std.Usize) => request.resource_row_loop0.body m segs s.1 s.2)
          (cur, i) n (.ok out) ∧
        out = WalkResource m (segs.val.drop i.val) cur := by
  intro k
  induction k with
  | zero =>
    intro cur i hi hk _
    have not_lt : ¬ i < segs.len := by change ¬ i.val < segs.len.val; rw [segs.len_val]; omega
    refine ⟨1, some cur, Nat.le_refl _, .done ?_, by rw [List.drop_eq_nil_of_le (by omega)]; rfl⟩
    simp only [request.resource_row_loop0.body, ite_eq_right not_lt]
  | succ k ih =>
    intro cur i hi hk hcur
    have lt : i.val < segs.val.length := by omega
    have i_lt : i < segs.len := by change i.val < segs.len.val; rw [segs.len_val]; exact lt
    have atCur : m.rows.val[cur.val]? = some m.rows.val[cur.val] := List.getElem?_eq_getElem hcur
    have atI : segs.val[i.val]? = some segs.val[i.val] := List.getElem?_eq_getElem lt
    obtain ⟨o, hfind, hspec⟩ := Triple.total (field_spec m.rows.val[cur.val] segs.val[i.val].bytes) trivial
    cases hf : named m.rows.val[cur.val] segs.val[i.val].bytes.val with
    | none =>
      refine ⟨1, none, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
      · simp only [request.resource_row_loop0.body, ite_eq_left i_lt, SchemaRules.index_known atCur,
          SchemaRules.index_known atI, show alloc.string.String.as_bytes _ = .ok _ from rfl,
          bind_ok, hfind, hspec, hf]
      · rw [List.drop_eq_getElem_cons lt]; simp [WalkResource, atCur, hf]
    | some fld =>
      have hfc := first_message_row_exact fld
      cases hnext : FirstChild fld with
      | none =>
        refine ⟨1, none, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
        · simp only [request.resource_row_loop0.body, ite_eq_left i_lt, SchemaRules.index_known atCur,
            SchemaRules.index_known atI, show alloc.string.String.as_bytes _ = .ok _ from rfl,
            bind_ok, hfind, hspec, hf, hfc, hnext]
        · rw [List.drop_eq_getElem_cons lt]; simp [WalkResource, atCur, hf, hnext]
      | some next =>
        have hnext_in : next.val < m.rows.val.length := by
          obtain ⟨val, hv, hch⟩ := Option.bind_eq_some_iff.mp hnext
          have hmem : val ∈ fld.values.val := by
            cases hvs : fld.values.val with
            | nil => simp [hvs] at hv
            | cons v vs => rw [hvs] at hv; cases Option.some.inj hv; simp
          exact tree.inside next (children_mem atCur (List.mem_of_find?_eq_some hf)
            (List.mem_filterMap.mpr ⟨val, hmem, hch⟩))
        have i1_room : i.val + 1 < UScalarTy.Usize.size := by have := segs.bound; omega
        have inc : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok ⟨i.val + 1, i1_room⟩ :=
          UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) i1_room
        have step : request.resource_row_loop0.body m segs cur i = .ok (.cont (next, ⟨i.val + 1, i1_room⟩)) := by
          simp only [request.resource_row_loop0.body, ite_eq_left i_lt, SchemaRules.index_known atCur,
            SchemaRules.index_known atI, show alloc.string.String.as_bytes _ = .ok _ from rfl,
            bind_ok, hfind, hspec, hf, hfc, hnext, inc]
        obtain ⟨n, out, hn, hrun, hout⟩ := ih next ⟨i.val + 1, i1_room⟩
          (by change i.val + 1 ≤ _; omega) (by change segs.val.length - (i.val + 1) = k; omega) hnext_in
        refine ⟨n + 1, out, Nat.succ_le_succ hn, .cont step hrun, ?_⟩
        rw [List.drop_eq_getElem_cons lt]; simp [WalkResource, atCur, hf, hnext, hout]

def ResourceRowOf (m : request.Message) (w : descriptor.Writer) (index : Std.Usize)
    (out : Option Std.Usize) : Prop :=
  if w.binding.per_item then
    ∃ c rowOpt, WriterContainerOf w.body c ∧ ItemAt m c index rowOpt ∧
      match rowOpt with
      | none => out = none
      | some item =>
        ∃ body1 segs, ItemFieldOf w.body c body1 ∧ PathLabels body1 segs ∧
          out = WalkResource m segs item
  else
    ∃ segs, PathLabels w.body segs ∧ out = WalkResource m segs ⟨0, by decide⟩

theorem ResourceRowOf.unique {m w i a b}
    (h : ResourceRowOf m w i a) (j : ResourceRowOf m w i b) : a = b := by
  unfold ResourceRowOf at h j
  by_cases hp : w.binding.per_item = true
  · rw [ite_eq_left hp] at h j
    obtain ⟨ca, ra, hca, hia, rest_a⟩ := h
    obtain ⟨cb, rb, hcb, hib, rest_b⟩ := j
    cases hca.unique hcb
    obtain ⟨sa, ⟨la, hla, ca'⟩, ea⟩ := hia
    obtain ⟨sb, ⟨lb, hlb, cb'⟩, eb⟩ := hib
    cases labels_unique hla hlb
    cases ca'.unique cb'
    cases ea.trans eb.symm
    cases ra with
    | none => exact rest_a.trans rest_b.symm
    | some item =>
      obtain ⟨ba, sga, hba, hsga, ea'⟩ := rest_a
      obtain ⟨bb, sgb, hbb, hsgb, eb'⟩ := rest_b
      cases hba.unique hbb
      cases labels_unique hsga hsgb
      exact ea'.trans eb'.symm
  · rw [ite_eq_right hp] at h j
    obtain ⟨sga, hsga, ea⟩ := h
    obtain ⟨sgb, hsgb, eb⟩ := j
    cases labels_unique hsga hsgb
    exact ea.trans eb.symm

theorem ResourceRowOf.under {m w i r} (h : ResourceRowOf m w i (some r)) : Under m r := by
  unfold ResourceRowOf at h
  by_cases hp : w.binding.per_item = true
  · rw [ite_eq_left hp] at h
    obtain ⟨_, ro, _, hro, rest⟩ := h
    cases ro with
    | none => cases rest
    | some item =>
      obtain ⟨_, _, _, _, eq⟩ := rest
      exact walk_resource_under (ItemAt.under hro) eq.symm
  · rw [ite_eq_right hp] at h
    obtain ⟨_, _, eq⟩ := h
    exact walk_resource_under (Under.root m) eq.symm

theorem resource_row_exact (m : request.Message) (w : descriptor.Writer) (i : Std.Usize)
    (sound : Sound m)
    (bodyValid : Utf8Valid w.body.bytes.val)
    (bodyRoom : w.body.bytes.val.length + w.body.bytes.val.length + 12 < UScalarTy.Usize.size)
    (live : w.body.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax) :
    Gives Eq (request.resource_row m w i) (ResourceRowOf m w i) := by
  refine of_total ?_ (fun _ _ => ResourceRowOf.unique)
  unfold request.resource_row
  rw [textClone, bind_ok]
  by_cases hp : w.binding.per_item = true
  · rw [ite_eq_left hp]
    obtain ⟨c, _, hc_run, rfl, hc_law⟩ := writer_container_exact w.body
    have hc := (hc_law c).mpr rfl
    have ⟨cv, cl⟩ := hc.input bodyValid
    obtain ⟨ro, _, hro_run, rfl, hro_law⟩ := Binder.item_at m sound.tree c i cv (by omega)
    have hro := (hro_law ro).mpr rfl
    rw [hc_run, bind_ok, hro_run, bind_ok]
    cases ro with
    | none => exact ⟨none, rfl, by rw [ResourceRowOf, ite_eq_left hp]; exact ⟨c, none, hc, hro, rfl⟩⟩
    | some item =>
      have hin : item.val < m.rows.val.length := (ItemAt.under hro).inside sound
      obtain ⟨body1, _, hb1_run, rfl, hb1_law⟩ := item_field_exact w.body c (by omega) live
      have hb1 := (hb1_law body1).mpr rfl
      have ⟨bv, bl⟩ := hb1.input bodyValid
      obtain ⟨segs, hsp_run, hlabels, _, _⟩ := RequestSegments.split body1 bv (by omega)
      obtain ⟨n, out, hn, hrun, hout⟩ := walk_resource_loop_runs m sound.tree segs
        segs.val.length item ⟨0, by decide⟩ (Nat.zero_le _) (by simp) hin
      have budget : n ≤ LoopBound.steps (item, (⟨0, by decide⟩ : Std.Usize)) := by
        simp only [LoopBound.steps]
        have := segs.bound; have := sound.rows; have := BindingReads.big
        unfold Aeneas.Bounded.Capacity.isizeMax at live
        omega
      have call : request.resource_row_loop0 m item segs ⟨0, by decide⟩ = .ok out := hrun.iterate_eq budget
      dsimp only
      rw [hb1_run, bind_ok, show alloc.string.String.deref body1 = .ok body1 from rfl, bind_ok, hsp_run, bind_ok]
      exact ⟨out, call, by rw [ResourceRowOf, ite_eq_left hp]; exact ⟨c, some item, hc, hro, body1, segs.val, hb1, hlabels, by simpa using hout⟩⟩
  · rw [ite_eq_right hp]
    obtain ⟨segs, hsp_run, hlabels, _, _⟩ := RequestSegments.split w.body bodyValid (by omega)
    obtain ⟨n, out, hn, hrun, hout⟩ := walk_resource_loop_runs m sound.tree segs
      segs.val.length ⟨0, by decide⟩ ⟨0, by decide⟩ (Nat.zero_le _) (by simp) sound.tree.root
    have budget : n ≤ LoopBound.steps ((⟨0, by decide⟩ : Std.Usize), (⟨0, by decide⟩ : Std.Usize)) := by
      simp only [LoopBound.steps]; have := segs.bound; omega
    have call : request.resource_row_loop1 m ⟨0, by decide⟩ segs ⟨0, by decide⟩ = .ok out := hrun.iterate_eq budget
    rw [show alloc.string.String.deref w.body = .ok w.body from rfl, bind_ok, hsp_run, bind_ok]
    exact ⟨out, call, by rw [ResourceRowOf, ite_eq_right hp]; exact ⟨segs.val, hlabels, by simpa using hout⟩⟩

/-! ## `collect_populated` and `writer_selection` -/

def JoinPathOf (pref name out : Str) : Prop :=
  let bytes := (if pref.bytes.val = [] then pref.bytes.val else pref.bytes.val ++ [⟨46, by decide⟩]) ++ name.bytes.val
  Pick (Utf8Valid bytes) (fun s => s.bytes.val = bytes) (· = Str.ofBytes []) out

theorem JoinPathOf.unique {p n a b} (h : JoinPathOf p n a) (j : JoinPathOf p n b) : a = b := by
  dsimp only [JoinPathOf] at h j
  by_cases hv : Utf8Valid ((if p.bytes.val = [] then p.bytes.val else p.bytes.val ++ [⟨46, by decide⟩]) ++ n.bytes.val)
  · rw [pick_true hv] at h j; exact str_eq_of_bytes (h.trans j.symm)
  · rw [pick_false hv] at h j; exact h.trans j.symm

private theorem join_path_text_exact (pref name : Str)
    (room : pref.bytes.val.length + name.bytes.val.length + 1 < UScalarTy.Usize.size) :
    Gives Eq (request.join_path_text pref name) (JoinPathOf pref name) := by
  refine of_total ?_ (fun _ _ => JoinPathOf.unique)
  unfold request.join_path_text
  have hcopy : alloc.slice.Slice.to_vec core.clone.CloneU8 pref.bytes = .ok pref.bytes :=
    alloc.slice.Slice.to_vec_eq_self_iff.mpr fun _ _ => rfl
  rw [show alloc.string.String.as_bytes pref = .ok pref.bytes from rfl, bind_ok, hcopy, bind_ok]
  have he : alloc.vec.Vec.is_empty pref.bytes = .ok (decide (pref.bytes.val = [])) := by
    unfold alloc.vec.Vec.is_empty
    by_cases h : pref.bytes.val = [] <;> simp [h]
  rw [he, bind_ok]
  have hbytes1 : ∃ b1 : alloc.vec.Vec Std.U8,
      (if decide (pref.bytes.val = []) then Result.ok pref.bytes
        else alloc.vec.Vec.push pref.bytes ⟨46, by decide⟩) = .ok b1 ∧
      b1.val = if pref.bytes.val = [] then pref.bytes.val else pref.bytes.val ++ [⟨46, by decide⟩] := by
    by_cases hemp : pref.bytes.val = []
    · exact ⟨pref.bytes, by simp [hemp], by simp [hemp]⟩
    · obtain ⟨b1, hp, hb1⟩ := Triple.total (Triple.push_spec pref.bytes ⟨46, by decide⟩) (by omega)
      exact ⟨b1, by simp [hemp, hp], by simp [hemp, hb1]⟩
  obtain ⟨b1, hb1_run, hb1⟩ := hbytes1
  have finish : ∀ (b1' : alloc.vec.Vec Std.U8),
      b1'.val = (if pref.bytes.val = [] then pref.bytes.val else pref.bytes.val ++ [⟨46, by decide⟩]) →
      ∃ out, (do
        let s1 ← alloc.string.String.as_bytes name
        let bytes2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b1' s1
        let r ← alloc.string.String.from_utf8 bytes2
        match r with
        | core.result.Result.Ok value => Result.ok value
        | core.result.Result.Err _ => alloc.string.String.new) = .ok out ∧
      JoinPathOf pref name out := by
    intro b1' hb1'
    have hb1_len : b1'.val.length ≤ pref.bytes.val.length + 1 := by
      rw [hb1']; split <;> simp
    have hb2_fit : b1'.val.length + name.bytes.val.length < UScalarTy.Usize.size := by omega
    let b2 : alloc.vec.Vec Std.U8 := ⟨b1'.val ++ name.bytes.val, by simp; omega⟩
    have hext : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b1' name.bytes = .ok b2 :=
      alloc.vec.Vec.extend_from_slice_of_identity (fun _ _ => rfl) hb2_fit rfl
    rw [show alloc.string.String.as_bytes name = .ok name.bytes from rfl, bind_ok, hext, bind_ok]
    obtain ⟨r, hutf, hr⟩ := from_utf8_total b2
    rw [hutf, bind_ok]
    have hb2_eq : b2.val = (if pref.bytes.val = [] then pref.bytes.val else pref.bytes.val ++ [⟨46, by decide⟩]) ++ name.bytes.val := by
      simp [b2, hb1']
    cases r with
    | Ok s => exact ⟨s, rfl, .inl ⟨hb2_eq ▸ hr.2, hr.1.trans hb2_eq⟩⟩
    | Err _ => exact ⟨Str.ofBytes [], rfl, .inr ⟨hb2_eq ▸ hr, rfl⟩⟩
  obtain ⟨out, hout_run, hout⟩ := finish b1 hb1
  refine ⟨out, ?_, hout⟩
  by_cases hemp : pref.bytes.val = []
  · simp only [hemp, decide_true, ite_true] at hb1_run ⊢
    cases hb1_run
    exact hout_run
  · simp only [hemp, decide_false, Bool.false_eq_true, ite_false] at hb1_run ⊢
    rw [hb1_run, bind_ok]
    exact hout_run

def RowHasPopulated (m : request.Message) (row : Std.Usize) : Prop :=
  ∃ rec, m.rows.val[row.val]? = some rec ∧ ∃ f ∈ rec.fields.val, f.populated = true

private theorem row_has_populated_exact (m : request.Message) (row : Std.Usize) (hin : row.val < m.rows.val.length) :
    Gives Eq (request.row_has_populated m row) (fun b => b = true ↔ RowHasPopulated m row) := by
  have atRow : m.rows.val[row.val]? = some m.rows.val[row.val] := List.getElem?_eq_getElem hin
  have walk : ∀ (k : Nat) (i : Std.Usize), i.val ≤ m.rows.val[row.val].fields.val.length →
      m.rows.val[row.val].fields.val.length - i.val = k →
      ∃ n b, n ≤ k + 1 ∧
        Runs (request.row_has_populated_loop.body m row) i n (.ok b) ∧
        (b = true ↔ ∃ f ∈ m.rows.val[row.val].fields.val.drop i.val, f.populated = true) := by
    intro k
    induction k with
    | zero =>
      intro i hi hk
      have not_lt : ¬ i < m.rows.val[row.val].fields.len := by
        change ¬ i.val < m.rows.val[row.val].fields.len.val; rw [m.rows.val[row.val].fields.len_val]; omega
      refine ⟨1, false, Nat.le_refl _, .done ?_, by rw [List.drop_eq_nil_of_le (by omega)]; simp⟩
      simp only [request.row_has_populated_loop.body, SchemaRules.index_known atRow, bind_ok, ite_eq_right not_lt]
    | succ k ih =>
      intro i hi hk
      have lt : i.val < m.rows.val[row.val].fields.val.length := by omega
      have i_lt : i < m.rows.val[row.val].fields.len := by
        change i.val < m.rows.val[row.val].fields.len.val; rw [m.rows.val[row.val].fields.len_val]; exact lt
      have atI : m.rows.val[row.val].fields.val[i.val]? = some m.rows.val[row.val].fields.val[i.val] :=
        List.getElem?_eq_getElem lt
      by_cases hp : m.rows.val[row.val].fields.val[i.val].populated = true
      · refine ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
        · simp only [request.row_has_populated_loop.body, SchemaRules.index_known atRow, bind_ok,
            ite_eq_left i_lt, SchemaRules.index_known atI, hp, ite_true]
        · rw [List.drop_eq_getElem_cons lt]
          exact ⟨fun _ => ⟨_, List.mem_cons_self, hp⟩, fun _ => rfl⟩
      · have i1_room : i.val + 1 < UScalarTy.Usize.size := by have := m.rows.val[row.val].fields.bound; omega
        have inc : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok ⟨i.val + 1, i1_room⟩ :=
          UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) i1_room
        have step : request.row_has_populated_loop.body m row i = .ok (.cont ⟨i.val + 1, i1_room⟩) := by
          simp only [request.row_has_populated_loop.body, SchemaRules.index_known atRow, bind_ok,
            ite_eq_left i_lt, SchemaRules.index_known atI, ite_eq_right hp, inc]
        obtain ⟨n, b, hn, hrun, hiff⟩ := ih ⟨i.val + 1, i1_room⟩
          (by change i.val + 1 ≤ _; omega) (by change _ - (i.val + 1) = k; omega)
        refine ⟨n + 1, b, Nat.succ_le_succ hn, .cont step hrun, ?_⟩
        rw [List.drop_eq_getElem_cons lt, hiff]
        exact ⟨fun ⟨f, hf, e⟩ => ⟨f, List.mem_cons_of_mem _ hf, e⟩,
          fun ⟨f, hf, e⟩ => by rcases List.mem_cons.mp hf with rfl | hf; exact (hp e).elim; exact ⟨f, hf, e⟩⟩
  obtain ⟨n, b, hn, hrun, hiff⟩ := walk m.rows.val[row.val].fields.val.length ⟨0, by decide⟩ (Nat.zero_le _) (by simp)
  have budget : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    simp only [LoopBound.steps]; have := m.rows.val[row.val].fields.bound; omega
  have call : request.row_has_populated_loop m row ⟨0, by decide⟩ = .ok b := hrun.iterate_eq budget
  exact of_total ⟨b, call, by simpa [RowHasPopulated, atRow] using hiff⟩
    fun x y hx hy => Bool.eq_iff_iff.mpr (hx.trans hy.symm)

def ShapeMemberOf (sh : descriptor.Shape) (msg : Std.Usize) (name : Str) : Option descriptor.WriteField :=
  (sh.messages.val[msg.val]?).bind fun ms => ms.val.find? (fun m => decide (m.name = name))

private theorem shape_member_exact (sh : descriptor.Shape) (msg : Std.Usize) (name : Str) :
    descriptor.Shape.member sh msg name = .ok (ShapeMemberOf sh msg name) := by
  unfold descriptor.Shape.member ShapeMemberOf
  by_cases lt : msg.val < sh.messages.val.length
  · have not_ge : ¬ msg ≥ sh.messages.len := by
      change ¬ msg.val ≥ sh.messages.len.val; rw [sh.messages.len_val]; omega
    have atM : sh.messages.val[msg.val]? = some sh.messages.val[msg.val] := List.getElem?_eq_getElem lt
    simp only [ite_eq_right not_ge, SchemaRules.index_known atM, bind_ok,
      alloc.vec.Vec.deref_eq, core.slice.Slice.iter]
    rw [show sh.messages.val[msg.val]? = some sh.messages.val[msg.val] from atM, Option.bind_some]
    suffices walk : ∀ (xs : List descriptor.WriteField),
        descriptor.Shape.member_loop ⟨xs⟩ name = .ok (xs.find? fun m => decide (m.name = name)) from
      walk sh.messages.val[msg.val].val
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases eq : x.name = name
      · have step : descriptor.Shape.member_loop.body name ⟨x :: xs⟩ = .ok (.done (some x)) := by
          simp only [descriptor.Shape.member_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
          rw [show alloc.string.String.eq x.name name = .ok (decide (x.name = name)) from by
            simp [textEquality x.name name]]
          simp [eq]
        exact (SchemaRules.iterate_done step).trans (by simp [eq])
      · have step : descriptor.Shape.member_loop.body name ⟨x :: xs⟩ = .ok (.cont ⟨xs⟩) := by
          simp only [descriptor.Shape.member_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
          rw [show alloc.string.String.eq x.name name = .ok (decide (x.name = name)) from by
            simp [textEquality x.name name]]
          simp [eq]
        exact (SchemaRules.iterate_step step).trans (ih.trans (by simp [eq]))
  · have ge : msg ≥ sh.messages.len := by
      change msg.val ≥ sh.messages.len.val; rw [sh.messages.len_val]; omega
    simp [ite_eq_left ge, List.getElem?_eq_none (Nat.le_of_not_gt lt)]

private theorem JoinPathOf.len {p n out : Str} (h : JoinPathOf p n out) :
    out.bytes.val.length ≤ p.bytes.val.length + n.bytes.val.length + 1 := by
  dsimp only [JoinPathOf] at h
  by_cases hv : Utf8Valid ((if p.bytes.val = [] then p.bytes.val else p.bytes.val ++ [⟨46, by decide⟩]) ++ n.bytes.val)
  · rw [pick_true hv] at h
    rw [h, List.length_append]
    split <;> simp <;> omega
  · rw [pick_false hv] at h
    rw [h]; simp [Str.ofBytes]

private theorem first_child_mem {f : request.Field} {r : Std.Usize} (h : FirstChild f = some r) :
    .Message r ∈ f.values.val := by
  obtain ⟨v, hv, hch⟩ := Option.bind_eq_some_iff.mp h
  have hmem : v ∈ f.values.val := by
    cases hvs : f.values.val with
    | nil => simp [hvs] at hv
    | cons x xs => rw [hvs] at hv; cases Option.some.inj hv; simp
  cases v with
  | Word _ => cases hch
  | Bytes _ => cases hch
  | Message x => cases Option.some.inj hch; exact hmem

def CollectFieldOf (m : request.Message) (f : request.Field) (cur : request.Populated)
    (w : descriptor.Writer) (q0 : List request.Populated) (o0 : List Str)
    (q1 : List request.Populated) (o1 : List Str) : Prop :=
  if f.populated then
    match ShapeMemberOf w.shape cur.message f.name with
    | none => q1 = q0 ∧ o1 = o0
    | some member =>
      if member.excluded then q1 = q0 ∧ o1 = o0
      else
        ∃ path, JoinPathOf cur.path f.name path ∧
          if member.collection then q1 = q0 ∧ o1 = o0 ++ [path]
          else
            match member.child with
            | none => q1 = q0 ∧ o1 = o0 ++ [path]
            | some child =>
              match FirstChild f with
              | none => q1 = q0 ∧ o1 = o0 ++ [path]
              | some row =>
                if RowHasPopulated m row then
                  q1 = q0 ++ [⟨row, child, path⟩] ∧ o1 = o0
                else if member.oneof.isSome then
                  q1 = q0 ∧ o1 = o0 ++ [path]
                else q1 = q0 ∧ o1 = o0
  else q1 = q0 ∧ o1 = o0

theorem CollectFieldOf.unique {m f cur w q0 o0 q1 o1 q2 o2}
    (h : CollectFieldOf m f cur w q0 o0 q1 o1) (j : CollectFieldOf m f cur w q0 o0 q2 o2) :
    q1 = q2 ∧ o1 = o2 := by
  unfold CollectFieldOf at h j
  by_cases hp : f.populated = true
  · rw [ite_eq_left hp] at h j
    cases hm : ShapeMemberOf w.shape cur.message f.name with
    | none => rw [hm] at h j; exact ⟨h.1.trans j.1.symm, h.2.trans j.2.symm⟩
    | some member =>
      simp only [hm] at h j
      cases hex : member.excluded with
      | true => simp only [hex, ite_true] at h j; exact ⟨h.1.trans j.1.symm, h.2.trans j.2.symm⟩
      | false =>
        simp only [hex, Bool.false_eq_true, ite_false] at h j
        obtain ⟨pa, hpa, ra⟩ := h
        obtain ⟨pb, hpb, rb⟩ := j
        cases hpa.unique hpb
        cases hc : member.collection with
        | true => simp only [hc, ite_true] at ra rb; exact ⟨ra.1.trans rb.1.symm, ra.2.trans rb.2.symm⟩
        | false =>
          simp only [hc, Bool.false_eq_true, ite_false] at ra rb
          cases hch : member.child with
          | none => rw [hch] at ra rb; exact ⟨ra.1.trans rb.1.symm, ra.2.trans rb.2.symm⟩
          | some child =>
            rw [hch] at ra rb
            cases hfc : FirstChild f with
            | none => rw [hfc] at ra rb; exact ⟨ra.1.trans rb.1.symm, ra.2.trans rb.2.symm⟩
            | some row =>
              rw [hfc] at ra rb
              by_cases hrp : RowHasPopulated m row
              · simp only [hrp, ite_true] at ra rb; exact ⟨ra.1.trans rb.1.symm, ra.2.trans rb.2.symm⟩
              · simp only [hrp, ite_false] at ra rb
                cases ho : member.oneof.isSome with
                | true => simp only [ho, ite_true] at ra rb; exact ⟨ra.1.trans rb.1.symm, ra.2.trans rb.2.symm⟩
                | false => simp only [ho, Bool.false_eq_true, ite_false] at ra rb; exact ⟨ra.1.trans rb.1.symm, ra.2.trans rb.2.symm⟩
  · rw [ite_eq_right hp] at h j; exact ⟨h.1.trans j.1.symm, h.2.trans j.2.symm⟩

private theorem collect_field_sound (m : request.Message) (f : request.Field) (cur : request.Populated)
    (w : descriptor.Writer) (q0 : alloc.vec.Vec request.Populated) (o0 : alloc.vec.Vec Str)
    (q1 : alloc.vec.Vec request.Populated) (o1 : alloc.vec.Vec Str)
    (hroom : cur.path.bytes.val.length + f.name.bytes.val.length + 1 < UScalarTy.Usize.size)
    (hrun : request.collect_populated_field m f cur w q0 o0 = .ok (q1, o1)) :
    CollectFieldOf m f cur w q0.val o0.val q1.val o1.val := by
  unfold request.collect_populated_field CollectFieldOf at *
  by_cases hp : f.populated = true
  · rw [ite_eq_left hp] at hrun ⊢
    rw [shape_member_exact w.shape cur.message f.name, bind_ok] at hrun
    cases hm : ShapeMemberOf w.shape cur.message f.name with
    | none => simp [hm] at hrun; rcases hrun with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | some member =>
      simp only [hm] at hrun ⊢
      cases hex : member.excluded with
      | true => simp [hex] at hrun ⊢; rcases hrun with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      | false =>
        simp only [hex, Bool.false_eq_true, ite_false] at hrun ⊢
        obtain ⟨path, _, hp_run, rfl, hp_law⟩ := join_path_text_exact cur.path f.name hroom
        have hpath := (hp_law path).mpr rfl
        rw [hp_run, bind_ok] at hrun
        refine ⟨path, hpath, ?_⟩
        cases hc : member.collection with
        | true =>
          simp only [hc, ite_true] at hrun ⊢
          obtain ⟨o1', ho1, heq⟩ := Follow.passed hrun
          cases heq
          exact ⟨rfl, (alloc.vec.Vec.push_eq_ok_iff.mp ho1)⟩
        | false =>
          simp only [hc, Bool.false_eq_true, ite_false] at hrun ⊢
          cases hch : member.child with
          | none =>
            simp only [hch] at hrun
            obtain ⟨o1', ho1, heq⟩ := Follow.passed hrun
            cases heq
            exact ⟨rfl, (alloc.vec.Vec.push_eq_ok_iff.mp ho1)⟩
          | some child =>
            simp only [hch, first_message_row_exact f, bind_ok] at hrun
            cases hfc : FirstChild f with
            | none =>
              simp only [hfc] at hrun
              obtain ⟨o1', ho1, heq⟩ := Follow.passed hrun
              cases heq
              exact ⟨rfl, (alloc.vec.Vec.push_eq_ok_iff.mp ho1)⟩
            | some row =>
              simp only [hfc] at hrun
              obtain ⟨b, hb_run, heq⟩ := Follow.passed hrun
              by_cases hin : row.val < m.rows.val.length
              · obtain ⟨b', _, hb'_run, rfl, hb'_law⟩ := row_has_populated_exact m row hin
                have hb_eq : b = b' := Result.ok.inj (hb_run.symm.trans hb'_run)
                subst hb_eq
                have hb_iff := (hb'_law b).mpr rfl
                cases b with
                | true =>
                  simp only [ite_true] at heq
                  obtain ⟨q1', hq1, heq'⟩ := Follow.passed heq
                  cases heq'
                  simp only [hb_iff.mp rfl, ite_true]
                  exact ⟨alloc.vec.Vec.push_eq_ok_iff.mp hq1, trivial⟩
                | false =>
                  have hno : ¬ RowHasPopulated m row := mt hb_iff.mpr Bool.false_ne_true
                  simp only [hno, ite_false]
                  simp only [Bool.false_eq_true, ite_false] at heq
                  cases ho : member.oneof.isSome with
                  | true =>
                    simp only [core.option.Option.is_some, ho, ite_true] at heq ⊢
                    obtain ⟨o1', ho1, heq'⟩ := Follow.passed heq
                    cases heq'
                    exact ⟨rfl, alloc.vec.Vec.push_eq_ok_iff.mp ho1⟩
                  | false =>
                    simp only [core.option.Option.is_some, ho, Bool.false_eq_true, ite_false] at heq ⊢
                    cases heq; exact ⟨rfl, rfl⟩
              · have hbad : request.row_has_populated_loop.body m row ⟨0, by decide⟩ = .fail .arrayOutOfBounds := by
                  simp [request.row_has_populated_loop.body, Slice.index_usize, hin]
                have hfail : request.row_has_populated m row = .fail .arrayOutOfBounds := by
                  unfold request.row_has_populated request.row_has_populated_loop loop iterate
                  have hpos : 0 < LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
                    simp only [LoopBound.steps]; rw [BindingReads.big]; omega
                  have hstep : LoopBound.steps (⟨0, by decide⟩ : Std.Usize) = (LoopBound.steps (⟨0, by decide⟩ : Std.Usize) - 1) + 1 := by omega
                  rw [hstep]
                  simp [hbad]
                cases hb_run.symm.trans hfail
  · rw [ite_eq_right hp] at hrun ⊢; cases hrun; exact ⟨rfl, rfl⟩

inductive CollectFieldsOf (m : request.Message) (cur : request.Populated) (w : descriptor.Writer) :
    List request.Field → List request.Populated → List Str → List request.Populated → List Str → Prop
  | nil : CollectFieldsOf m cur w [] q o q o
  | cons : CollectFieldOf m f cur w q o q1 o1 →
      CollectFieldsOf m cur w fs q1 o1 q2 o2 →
      CollectFieldsOf m cur w (f :: fs) q o q2 o2

theorem CollectFieldsOf.unique {m cur w fs q o q1 o1 q2 o2}
    (h : CollectFieldsOf m cur w fs q o q1 o1) (j : CollectFieldsOf m cur w fs q o q2 o2) :
    q1 = q2 ∧ o1 = o2 := by
  induction h with
  | nil => cases j; exact ⟨rfl, rfl⟩
  | cons hf _ ih =>
    cases j with
    | cons jf jt =>
      obtain ⟨rfl, rfl⟩ := CollectFieldOf.unique hf jf
      exact ih jt

inductive CollectBfsOf (m : request.Message) (w : descriptor.Writer) :
    Nat → List request.Populated → List Str → List Str → Prop
  | done : q.length ≤ at_ → CollectBfsOf m w at_ q o o
  | step : q[at_]? = some cur → m.rows.val[cur.row.val]? = some rec →
      CollectFieldsOf m cur w rec.fields.val q o q1 o1 →
      CollectBfsOf m w (at_ + 1) q1 o1 out →
      CollectBfsOf m w at_ q o out

theorem CollectBfsOf.unique {m w at_ q o o1 o2}
    (h : CollectBfsOf m w at_ q o o1) (j : CollectBfsOf m w at_ q o o2) : o1 = o2 := by
  induction h with
  | done hle =>
    cases j with
    | done => rfl
    | step hq => have := (List.getElem?_eq_some_iff.mp hq).1; omega
  | step hq hr hf _ ih =>
    cases j with
    | done hle => have := (List.getElem?_eq_some_iff.mp hq).1; omega
    | step jq jr jf jt =>
      cases hq.symm.trans jq
      cases hr.symm.trans jr
      obtain ⟨rfl, rfl⟩ := CollectFieldsOf.unique hf jf
      exact ih jt

def PopulatedOf (m : request.Message) (w : descriptor.Writer) (start : Std.Usize)
    (out : alloc.vec.Vec Str) : Prop :=
  CollectBfsOf m w 0 [⟨start, ⟨0, by decide⟩, Str.ofBytes []⟩] [] out.val

theorem PopulatedOf.unique {m w start a b}
    (h : PopulatedOf m w start a) (j : PopulatedOf m w start b) : a = b :=
  Slice.val_inj (CollectBfsOf.unique h j)

theorem collect_populated_exact (m : request.Message) (start : Std.Usize) (w : descriptor.Writer)
    (sound : Sound m) (hunder : Under m start) (hnamed : Named w) :
    Gives Eq (request.collect_populated m start w) (PopulatedOf m w start) ∧
      ∀ out, PopulatedOf m w start out → GuardsTotal.Short out.val := by
  have hbig := BindingReads.big
  have hrows := sound.rows
  obtain ⟨out, hrun, hshort⟩ := Triple.total (BindingReads.collect_populated_spec m start w) ⟨sound, hunder, hnamed⟩
  obtain ⟨n0, htop⟩ := hunder
  -- Prove soundness of `collect_populated_loop0` via `loop_partial` over `Queue` + `Near`.
  have hname_bound : ∀ (cur : request.Populated) (f : request.Field),
      (∃ x, ShapeMemberOf w.shape cur.message f.name = some x) →
      f.name.bytes.val.length ≤ 67108864 := by
    intro cur f ⟨x, hx⟩
    obtain ⟨ms, hms, hx'⟩ := Option.bind_eq_some_iff.mp hx
    have hx_mem := List.mem_of_find?_eq_some hx'
    have hname_eq : x.name = f.name :=
      of_decide_eq_true (List.find?_some (p := fun y : descriptor.WriteField => decide (y.name = f.name)) hx')
    exact hname_eq ▸ hnamed ms (List.mem_of_getElem? hms) x hx_mem
  have collect_field_step : ∀ (at_ : Nat) (cur : request.Populated) (rec : request.Row)
      (part : List request.Field) (f : request.Field) (fs : List request.Field)
      (q0 q1 : alloc.vec.Vec request.Populated) (o0 o1 : alloc.vec.Vec Str),
      rec.fields.val = part ++ f :: fs →
      Queue m n0 at_ part (rowsOf q0) →
      (rowsOf q0)[at_]? = some cur.row →
      m.rows.val[cur.row.val]? = some rec →
      Near (at_ + 2) (pathsOf q0) →
      cur.path.bytes.val.length ≤ (at_ + 1) * 67108865 →
      CollectFieldOf m f cur w q0.val o0.val q1.val o1.val →
      Queue m n0 at_ (part ++ [f]) (rowsOf q1) ∧
      (rowsOf q1)[at_]? = some cur.row ∧
      Near (at_ + 2) (pathsOf q1) := by
    intro at_ cur rec part f fs q0 q1 o0 o1 hsplit hq hat_cur hrec hnear hcur_bd hcf
    have stay : q1.val = q0.val →
        Queue m n0 at_ (part ++ [f]) (rowsOf q1) ∧
        (rowsOf q1)[at_]? = some cur.row ∧
        Near (at_ + 2) (pathsOf q1) := by
      intro eq
      exact ⟨by simpa only [rowsOf, eq] using hq.same f,
        by simpa only [rowsOf, eq] using hat_cur,
        by simpa only [pathsOf, eq] using hnear⟩
    unfold CollectFieldOf at hcf
    by_cases hp : f.populated = true
    · rw [ite_eq_left hp] at hcf
      cases hm : ShapeMemberOf w.shape cur.message f.name with
      | none => rw [hm] at hcf; exact stay hcf.1
      | some member =>
        simp only [hm] at hcf
        cases hex : member.excluded with
        | true => rw [hex] at hcf; simp only [ite_true] at hcf; exact stay hcf.1
        | false =>
          rw [hex] at hcf; simp only [Bool.false_eq_true, ite_false] at hcf
          obtain ⟨path, hpath, rest⟩ := hcf
          cases hc : member.collection with
          | true => rw [hc] at rest; simp only [ite_true] at rest; exact stay rest.1
          | false =>
            rw [hc] at rest; simp only [Bool.false_eq_true, ite_false] at rest
            cases hch : member.child with
            | none => rw [hch] at rest; exact stay rest.1
            | some child =>
              rw [hch] at rest
              cases hfc : FirstChild f with
              | none => rw [hfc] at rest; exact stay rest.1
              | some row =>
                rw [hfc] at rest
                by_cases hrp : RowHasPopulated m row
                · simp only [hrp, ite_true] at rest
                  have eq := rest.1
                  have hfnl := hname_bound cur f ⟨member, hm⟩
                  have hplen : path.bytes.val.length ≤ (at_ + 2) * 67108865 := by
                    have := hpath.len
                    have : (at_ + 2) * 67108865 = (at_ + 1) * 67108865 + 67108865 := by
                      rw [show at_ + 2 = (at_ + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
                    omega
                  have lt := (List.getElem?_eq_some_iff.mp hat_cur).1
                  refine ⟨?_, ?_, ?_⟩
                  · simp only [rowsOf, eq, List.map_append, List.map_cons, List.map_nil]
                    exact hq.push sound.tree hat_cur hrec hsplit (first_child_mem hfc)
                  · simp only [rowsOf, eq, List.map_append]
                    rw [List.getElem?_append_left lt]; exact hat_cur
                  · simp only [pathsOf, eq, List.map_append, List.map_cons, List.map_nil]
                    intro t ht
                    rcases List.mem_append.mp ht with ht | ht
                    · exact hnear t ht
                    · simp at ht; subst ht; exact hplen
                · simp only [hrp, ite_false] at rest
                  cases ho : member.oneof.isSome with
                  | true => simp only [ho, ite_true] at rest; exact stay rest.1
                  | false => simp only [ho, Bool.false_eq_true, ite_false] at rest; exact stay rest.1
    · rw [ite_eq_right hp] at hcf; exact stay hcf.1
  have inner_sound (at_ : Nat) (cur : request.Populated) (rec : request.Row)
      (hrec : m.rows.val[cur.row.val]? = some rec)
      (hpath_bd : cur.path.bytes.val.length ≤ (at_ + 1) * 67108865)
      (hat_bd : at_ ≤ m.rows.val.length)
      (it : core.slice.iter.Iter request.Field) (o0 : alloc.vec.Vec Str) (q0 : alloc.vec.Vec request.Populated)
      (hpart0 : ∃ part, rec.fields.val = part ++ it.remaining ∧ Queue m n0 at_ part (rowsOf q0))
      (hat_cur0 : (rowsOf q0)[at_]? = some cur.row)
      (hnear0 : Near (at_ + 2) (pathsOf q0)) :
      ⦃⌜True⌝⦄ request.collect_populated_loop0_loop0 it m.rows w o0 q0 cur.row cur.message cur.path
      ⦃⇓? r => ⌜CollectFieldsOf m cur w it.remaining q0.val o0.val r.2.val r.1.val ∧
        Queue m n0 at_ rec.fields.val (rowsOf r.2) ∧
        (rowsOf r.2)[at_]? = some cur.row ∧
        Near (at_ + 2) (pathsOf r.2)⌝⦄ := by
    refine Triple.loop_partial (body := fun (s : core.slice.iter.Iter request.Field × alloc.vec.Vec Str × alloc.vec.Vec request.Populated) =>
        request.collect_populated_loop0_loop0.body m.rows w cur.row cur.message cur.path s.1 s.2.1 s.2.2)
      (fun s => (∀ q1 o1, CollectFieldsOf m cur w s.1.remaining s.2.2.val s.2.1.val q1 o1 →
          CollectFieldsOf m cur w it.remaining q0.val o0.val q1 o1) ∧
        (∃ part, rec.fields.val = part ++ s.1.remaining ∧ Queue m n0 at_ part (rowsOf s.2.2)) ∧
        (rowsOf s.2.2)[at_]? = some cur.row ∧
        Near (at_ + 2) (pathsOf s.2.2))
      (fun r => CollectFieldsOf m cur w it.remaining q0.val o0.val r.2.val r.1.val ∧
        Queue m n0 at_ rec.fields.val (rowsOf r.2) ∧
        (rowsOf r.2)[at_]? = some cur.row ∧
        Near (at_ + 2) (pathsOf r.2))
      (by
        rintro ⟨⟨rem⟩, o', q'⟩ ⟨inv, ⟨part, hsplit, hq⟩, hat_cur, hnear⟩
        dsimp only at inv hsplit hq hat_cur hnear ⊢
        unfold request.collect_populated_loop0_loop0.body
        cases rem with
        | nil =>
          simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok]
          rw [List.append_nil] at hsplit
          exact Triple.partial_iff.mpr fun _ _ e => by
            cases e; exact ⟨inv q'.val o'.val .nil, hsplit ▸ hq, hat_cur, hnear⟩
        | cons f fs =>
          simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
          exact Triple.partial_iff.mpr fun _ _ eval => by
            obtain ⟨⟨q1, o1⟩, hcf, heq⟩ := Follow.passed eval
            cases heq
            have hcf_law : CollectFieldOf m f cur w q'.val o'.val q1.val o1.val := by
              by_cases hpop : f.populated = true
              · by_cases hmem : ∃ x, ShapeMemberOf w.shape cur.message f.name = some x
                · have fnl := hname_bound cur f hmem
                  have h1 : (at_ + 1) * 67108865 ≤ (m.rows.val.length + 1) * 67108865 :=
                    Nat.mul_le_mul_right 67108865 (Nat.succ_le_succ hat_bd)
                  have h2 : (m.rows.val.length + 1) * 67108865 ≤ 268435457 * 67108865 :=
                    Nat.mul_le_mul_right 67108865 (Nat.succ_le_succ hrows)
                  have hroom : cur.path.bytes.val.length + f.name.bytes.val.length + 1 < UScalarTy.Usize.size := by
                    rw [hbig]
                    have hsum : cur.path.bytes.val.length + f.name.bytes.val.length + 1 ≤ 268435457 * 67108865 + 67108865 := by
                      have := Nat.add_le_add (Nat.le_trans hpath_bd (Nat.le_trans h1 h2)) (Nat.add_le_add_right fnl 1)
                      exact this
                    exact Nat.lt_of_le_of_lt hsum (by decide)
                  exact collect_field_sound m f cur w q' o' q1 o1 hroom hcf
                · unfold request.collect_populated_field at hcf
                  rw [ite_eq_left hpop, shape_member_exact w.shape cur.message f.name, bind_ok] at hcf
                  cases hm : ShapeMemberOf w.shape cur.message f.name with
                  | none =>
                    simp [hm] at hcf; rcases hcf with ⟨rfl, rfl⟩
                    simp [CollectFieldOf, hpop, hm]
                  | some x => exact (hmem ⟨x, hm⟩).elim
              · unfold request.collect_populated_field at hcf
                rw [ite_eq_right hpop] at hcf; cases hcf; simp [CollectFieldOf, hpop]
            obtain ⟨hq1, hat_cur1, hnear1⟩ :=
              collect_field_step at_ cur rec part f fs q' q1 o' o1 hsplit hq hat_cur hrec hnear hpath_bd hcf_law
            exact ⟨fun q2 o2 htail => inv q2 o2 (.cons hcf_law htail),
              ⟨part ++ [f], by simp [hsplit], hq1⟩, hat_cur1, hnear1⟩)
      (it, o0, q0) ⟨fun _ _ h => h, hpart0, hat_cur0, hnear0⟩
  have outer_sound (qinit : alloc.vec.Vec request.Populated) (hqinit : qinit.val = [⟨start, ⟨0, by decide⟩, Str.ofBytes []⟩]) :
      ⦃⌜True⌝⦄ request.collect_populated_loop0 m w (alloc.vec.Vec.new Str) qinit ⟨0, by decide⟩
      ⦃⇓? out => ⌜PopulatedOf m w start out⌝⦄ := by
    refine Triple.loop_partial
      (body := fun (s : alloc.vec.Vec Str × alloc.vec.Vec request.Populated × Std.Usize) =>
        request.collect_populated_loop0.body m w s.1 s.2.1 s.2.2)
      (fun s => (∀ o, CollectBfsOf m w s.2.2.val s.2.1.val s.1.val o →
          CollectBfsOf m w 0 [⟨start, ⟨0, by decide⟩, Str.ofBytes []⟩] [] o) ∧
        Queue m n0 s.2.2.val [] (rowsOf s.2.1) ∧
        s.2.2.val ≤ s.2.1.val.length ∧
        Near (s.2.2.val + 1) (pathsOf s.2.1))
      (fun out => PopulatedOf m w start out)
      (by
        rintro ⟨o', q', at_⟩ ⟨inv, hq, hat_le, hnear⟩
        dsimp only at inv hq hat_le hnear ⊢
        unfold request.collect_populated_loop0.body
        by_cases hlt : at_.val < q'.val.length
        · have hat : at_ < q'.len := by change at_.val < q'.len.val; rw [q'.len_val]; exact hlt
          have atQ : q'.val[at_.val]? = some q'.val[at_.val] := List.getElem?_eq_getElem hlt
          let cur := q'.val[at_.val]
          have hcur_bd : cur.path.bytes.val.length ≤ (at_.val + 1) * 67108865 :=
            hnear _ (List.mem_map.mpr ⟨cur, List.mem_of_getElem? atQ, rfl⟩)
          have hqlen_le : q'.val.length ≤ m.rows.val.length := by
            simpa only [rowsOf, List.length_map] using hq.length_le sound.tree
          have hat_cur : (rowsOf q')[at_.val]? = some cur.row := rowsOf_at atQ
          simp only [ite_eq_left hat, SchemaRules.index_known atQ, bind_ok, textClone]
          exact Triple.partial_iff.mpr fun _ _ eval => by
            obtain ⟨rec, hrec, eval1⟩ := Follow.passed eval
            have hrec_at : m.rows.val[cur.row.val]? = some rec := by
              by_cases hrlt : cur.row.val < m.rows.val.length
              · rw [SchemaRules.index_known (List.getElem?_eq_getElem hrlt)] at hrec
                exact (List.getElem?_eq_getElem hrlt).trans (congrArg some (Result.ok.inj hrec))
              · have hbad : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Row) m.rows cur.row =
                    .fail .arrayOutOfBounds := by
                  rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
                  unfold Slice.index_usize
                  exact dite_eq_right (by rw [Slice.len_val]; exact hrlt)
                cases hrec.symm.trans hbad
            simp only [alloc.vec.Vec.deref_eq, core.slice.Slice.iter, bind_ok] at eval1
            obtain ⟨⟨o1, q1⟩, hinner, eval2⟩ := Follow.passed eval1
            obtain ⟨hfields, hq1, hat_cur1, hnear1⟩ := Triple.of_ok
              (inner_sound at_.val cur rec hrec_at hcur_bd (by omega) ⟨rec.fields.val⟩ o' q'
                ⟨[], by simp, hq⟩ hat_cur (hnear.mono (Nat.le_succ _))) trivial hinner
            obtain ⟨at1, hinc, heq⟩ := Follow.passed eval2
            cases heq
            have hat1 : at1.val = at_.val + 1 := UScalar.add_eq_ok_iff.mp hinc
            have hlt1 : at_.val < q1.val.length := by
              have := (List.getElem?_eq_some_iff.mp hat_cur1).1
              simpa [rowsOf] using this
            refine ⟨fun o ho => inv o (.step atQ hrec_at hfields (hat1 ▸ ho)),
              hat1 ▸ hq1.next hat_cur1 hrec_at rfl, by dsimp only; omega, ?_⟩
            rw [hat1]; exact hnear1
        · have hnot : ¬ at_ < q'.len := by change ¬ at_.val < q'.len.val; rw [q'.len_val]; exact hlt
          simp only [ite_eq_right hnot]
          exact Triple.partial_iff.mpr fun _ _ e => by
            cases e; exact inv o'.val (.done (Nat.le_of_not_gt hlt)))
      (alloc.vec.Vec.new Str, qinit, ⟨0, by decide⟩)
      ⟨by simp [hqinit],
        ⟨by simp [rowsOf, hqinit], start, [], by simp [rowsOf, hqinit], htop, by simp⟩,
        by simp [hqinit],
        by simp [Near, hqinit, Str.ofBytes]⟩
  have hpop : PopulatedOf m w start out := by
    unfold request.collect_populated at hrun
    obtain ⟨qinit, hpush, hloop⟩ := Follow.passed (by simpa [bind_ok, alloc.string.String.new] using hrun)
    have hqinit : qinit.val = [⟨start, ⟨0, by decide⟩, Str.ofBytes []⟩] := by
      have hp := alloc.vec.Vec.push_eq_ok_iff.mp hpush
      rw [hp]; rfl
    exact Triple.of_ok (outer_sound qinit hqinit) trivial hloop
  exact ⟨of_total ⟨out, hrun, hpop⟩ (fun _ _ => PopulatedOf.unique),
    fun o ho => by cases PopulatedOf.unique ho hpop; exact hshort⟩

/-! ## `writer_selection` -/

def WriterSelectionOf (m : request.Message) (d : descriptor.Method) (w : descriptor.Writer) (i : Std.Usize)
    (s : guards.Selection) : Prop :=
  ∃ rowOpt pop,
    ResourceRowOf m w i rowOpt ∧
    (match rowOpt with
      | none => pop.val = []
      | some row => PopulatedOf m w row pop) ∧
    s.populated = some pop ∧
    WriterMasksOf m d w i s.masks ∧
    (s.upsert = true ↔ WriterUpsertOf m d w i)

theorem WriterSelectionOf.unique {m d w i a b}
    (h : WriterSelectionOf m d w i a) (j : WriterSelectionOf m d w i b) : a = b := by
  obtain ⟨ra, pa, hra, hpa, hspa, hma, hua⟩ := h
  obtain ⟨rb, pb, hrb, hpb, hspb, hmb, hub⟩ := j
  cases hra.unique hrb
  have hpeq : pa = pb := by
    cases ra with
    | none => exact Slice.val_inj (hpa.trans hpb.symm)
    | some row => exact PopulatedOf.unique hpa hpb
  cases hpeq
  have hp_eq := hspa.trans hspb.symm
  have hm_eq := writer_masks_unique hma hmb
  have hu := Bool.eq_iff_iff.mpr (hua.trans hub.symm)
  cases a; cases b
  dsimp only at hp_eq hm_eq hu
  cases hp_eq; cases hm_eq; cases hu; rfl

theorem WriterSelectionOf.fitting {m d w i s} (sound : Sound m) (hnamed : Named w)
    (h : WriterSelectionOf m d w i s) : GuardsTotal.Fitting s := by
  obtain ⟨ro, pop, hro, hpop, hsp, hm, _⟩ := h
  refine ⟨writer_masks_short sound hm, fun p hp => ?_⟩
  cases Option.some.inj (hp.symm.trans hsp)
  cases ro with
  | none => simp [GuardsTotal.Short, hpop]
  | some row => exact (collect_populated_exact m row w sound hro.under hnamed).2 pop hpop

theorem writer_selection_exact (m : request.Message) (d : descriptor.Method) (w : descriptor.Writer) (i : Std.Usize)
    (sound : Sound m) (hnamed : Named w)
    (bodyValid : Utf8Valid w.body.bytes.val)
    (bodyRoom : w.body.bytes.val.length + w.body.bytes.val.length + 12 < UScalarTy.Usize.size)
    (live : w.body.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax) :
    Gives Eq (request.writer_selection m d w i) (WriterSelectionOf m d w i) := by
  refine of_total ?_ (fun _ _ => WriterSelectionOf.unique)
  unfold request.writer_selection
  obtain ⟨ro, _, hro_run, rfl, hro_law⟩ := resource_row_exact m w i sound bodyValid bodyRoom live
  have hro := (hro_law ro).mpr rfl
  rw [hro_run, bind_ok]
  have hpop_runs : ∃ pop,
      (match ro with
        | none => Result.ok (alloc.vec.Vec.new Str)
        | some row => request.collect_populated m row w) = .ok pop ∧
      (match ro with | none => pop.val = [] | some row => PopulatedOf m w row pop) := by
    cases ro with
    | none => exact ⟨alloc.vec.Vec.new Str, rfl, rfl⟩
    | some row =>
      obtain ⟨pop, _, hp_run, rfl, hp_law⟩ :=
        (collect_populated_exact m row w sound hro.under hnamed).1
      exact ⟨pop, hp_run, (hp_law pop).mpr rfl⟩
  obtain ⟨pop, hpop_run, hpop⟩ := hpop_runs
  obtain ⟨masks, _, hm_run, rfl, hm_law⟩ := writer_masks_exact m d w i sound bodyValid (by omega)
  have hm := (hm_law masks).mpr rfl
  obtain ⟨up, _, hu_run, rfl, hu_law⟩ := writer_upsert_exact m d w i sound bodyValid (by omega)
  have hu := (hu_law up).mpr rfl
  cases ro with
  | none =>
    simp only [bind_ok] at hpop_run ⊢
    cases hpop_run
    refine ⟨⟨some (alloc.vec.Vec.new Str), masks, up⟩, ?_, none, alloc.vec.Vec.new Str, hro, hpop, rfl, hm, hu⟩
    rw [hm_run, bind_ok, hu_run, bind_ok]
  | some row =>
    refine ⟨⟨some pop, masks, up⟩, ?_, some row, pop, hro, hpop, rfl, hm, hu⟩
    simp only [hpop_run, bind_ok, hm_run, hu_run]

#print axioms writer_container_exact
#print axioms mask_from_field_exact
#print axioms writer_masks_exact
#print axioms writer_upsert_exact
#print axioms resource_row_exact
#print axioms collect_populated_exact
#print axioms writer_selection_exact

end AuthzProof.Binder
