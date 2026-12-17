module
public import AuthzProof.ClientComplete

/-! Companion laws closing the remaining client gaps: exact allowed-key
    filtering over arbitrary catalogs, accepted receive branches and
    receive totality under explicit size/UTF-8 premises, batch/always-partial
    offer branches and offer totality, usable-method helper totality, and
    preservation of the client representation invariant. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof
open AuthzProof.RequestTotalLaws
open AuthzProof.ClientComplete
namespace AuthzProof.ClientRemaining

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

-- ---------------------------------------------------------------------------
-- Shared slice/list and loop helpers.

private theorem drop_head_eq {α : Type} {value : List α} {start : Std.Usize}
    {x : α} {rest : List α} (h : start.val < value.length)
    (hd : value.drop start.val = x :: rest) :
    value[start.val] = x ∧ value.drop (start.val + 1) = rest := by
  rw [List.drop_eq_getElem_cons h] at hd
  injection hd with hval htail
  exact ⟨hval, htail⟩

private theorem drop_index {α : Type} (s : Slice α) (i : Std.Usize) (x : α)
    (rest : List α) (hdrop : s.val.drop i.val = x :: rest) :
    Slice.index_usize s i = .ok x := by
  have hhead : s.val[i.val]? = some x := by
    rw [← List.head?_drop, hdrop]; rfl
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hhead
  exact Slice.index_usize_eq_ok_iff.mpr ⟨hlt, heq⟩

private theorem addOneOk (i : Std.Usize) (h : i.val + 1 < UScalarTy.Usize.size) :
    i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, h⟩ :=
  UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) h

private theorem optTextClone (o : Option name.Text) :
    core.option.Option.clone name.Text.Insts.CoreCloneClone o = .ok o :=
  core.option.Option.clone_eq_self_iff.mpr (fun _ _ => textClone _)

private theorem textEmptyIff (t : name.Text) :
    name.Text.is_empty t = .ok (decide (t.val = [])) :=
  textIsEmpty t

-- ---------------------------------------------------------------------------
-- 1. allowed_keys: arbitrary nonempty catalogs, exact filter/order.

/-- Exact source condition for a root-target key entry. -/
def AllowedRootStep (c : client.Client) (now : freshness.Timestamp)
    (k : descriptor.Key) (o : Option name.Text) : Prop :=
  ∃ domain : Slice domain.Pattern,
    client.target_patterns c.catalog k.permission.key = .ok domain ∧
    ((domain.val = [] ∧ o = none) ∨
     (domain.val ≠ [] ∧
       (client.root_key_allowed c.history k.permission.key domain now = .ok true ∧
         o = some k.permission.key)) ∨
     (domain.val ≠ [] ∧
       (client.root_key_allowed c.history k.permission.key domain now = .ok false ∧
         o = none)))

/-- Exact source condition for a non-root resource target key entry. -/
def AllowedResourceStep (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp) (k : descriptor.Key) (o : Option name.Text) : Prop :=
  ∃ domain : Slice domain.Pattern,
    client.target_patterns c.catalog k.permission.key = .ok domain ∧
    ((domain.val = [] ∧ o = none) ∨
     (domain.val ≠ [] ∧
       ((client.key_reaches_patterns domain target = .ok false ∧ o = none) ∨
        (client.key_reaches_patterns domain target = .ok true ∧
          ((client.Client.scope_allowed c k.permission.key target domain now = .ok true ∧
              o = some k.permission.key) ∨
           (client.Client.scope_allowed c k.permission.key target domain now = .ok false ∧
              o = none))))))

private theorem key_scan_run
    (keys : Slice descriptor.Key)
    (body : alloc.vec.Vec name.Text × Std.Usize →
      Result (ControlFlow (alloc.vec.Vec name.Text × Std.Usize)
        (alloc.vec.Vec name.Text)))
    (entry : descriptor.Key → Option name.Text)
    (hdone : ∀ (i : Std.Usize) (out : alloc.vec.Vec name.Text),
      keys.val.length ≤ i.val → body (out, i) = .ok (.done out))
    (hcont : ∀ (k : descriptor.Key) (rest : List descriptor.Key) (i : Std.Usize)
      (out : alloc.vec.Vec name.Text),
      keys.val.drop i.val = k :: rest →
      out.val.length + (k :: rest).length < UScalarTy.Usize.size →
      ∃ (out' : alloc.vec.Vec name.Text) (j : Std.Usize),
        j.val = i.val + 1 ∧
        out'.val = out.val ++ (match entry k with | none => [] | some y => [y]) ∧
        body (out, i) = .ok (.cont (out', j))) :
    ∀ (tail : List descriptor.Key) (i : Std.Usize) (out : alloc.vec.Vec name.Text),
      keys.val.drop i.val = tail →
      i.val + tail.length = keys.val.length →
      out.val.length + tail.length < UScalarTy.Usize.size →
      ∃ out', Runs body (out, i) (tail.length + 1) (.ok out') ∧
        out'.val = out.val ++ tail.filterMap entry := by
  intro tail
  induction tail with
  | nil =>
    intro i out hdrop hlen hroom
    have hle := List.drop_eq_nil_iff.mp hdrop
    have hstep := hdone i out (by omega)
    exact ⟨out, Runs.done hstep, by simp⟩
  | cons k rest ih =>
    intro i out hdrop hlen hroom
    obtain ⟨out1, j, hj, hout1, hstep⟩ := hcont k rest i out hdrop hroom
    have hdrop1 : keys.val.drop j.val = rest := by
      rw [hj]
      have := congrArg List.tail hdrop
      rw [List.tail_drop] at this
      simpa using this
    have hlen1 : j.val + rest.length = keys.val.length := by
      simp only [List.length_cons] at hlen; omega
    have hroom1 : out1.val.length + rest.length < UScalarTy.Usize.size := by
      have hle : (match entry k with | none => [] | some y => [y]).length ≤ 1 := by
        cases entry k <;> simp
      have hlenapp : out1.val.length = out.val.length +
          (match entry k with | none => [] | some y => [y]).length := by
        rw [hout1]; exact List.length_append
      simp only [List.length_cons] at hroom
      omega
    obtain ⟨out2, run2, hout2⟩ := ih j out1 hdrop1 hlen1 hroom1
    refine ⟨out2, Runs.cont hstep run2, ?_⟩
    rw [hout2, hout1]
    cases h : entry k <;> simp [h, List.append_assoc]

private theorem allowed_keys_loop0_hdone (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp) (i : Std.Usize) (out : alloc.vec.Vec name.Text)
    (hlen : c.catalog.keys.val.length ≤ i.val) :
    (fun st => client.Client.allowed_keys_loop0.body c target now st.1 st.2) (out, i) =
      .ok (.done out) := by
  have hnot : ¬ (i < Slice.len c.catalog.keys) := by
    show ¬ i.val < c.catalog.keys.val.length; omega
  simp [client.Client.allowed_keys_loop0.body, descriptor.Catalog.impl.keys,
    alloc.vec.Vec.deref_eq, hnot]

private def allowed_keys_loop1_body (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp) (st : alloc.vec.Vec name.Text × Std.Usize) :=
  client.Client.allowed_keys_loop1.body c.catalog c.session c.retention
    c.generation c.pending c.subject c.floor c.loaded_etag c.history target now st.1 st.2

private theorem allowed_keys_loop1_eq (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp) (out : alloc.vec.Vec name.Text) (i : Std.Usize) :
    client.Client.allowed_keys_loop1 c.catalog c.session c.retention
      c.generation c.pending c.subject c.floor c.loaded_etag c.history target now out i =
      loop (allowed_keys_loop1_body c target now) (out, i) := rfl

private theorem allowed_keys_loop1_hdone (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp) (i : Std.Usize) (out : alloc.vec.Vec name.Text)
    (hlen : c.catalog.keys.val.length ≤ i.val) :
    allowed_keys_loop1_body c target now (out, i) = .ok (.done out) := by
  have hnot : ¬ (i < Slice.len c.catalog.keys) := by
    show ¬ i.val < c.catalog.keys.val.length; omega
  simp [allowed_keys_loop1_body, client.Client.allowed_keys_loop1.body,
    descriptor.Catalog.impl.keys, alloc.vec.Vec.deref_eq, hnot]

private theorem allowed_keys_loop0_step (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp) (entry : descriptor.Key → Option name.Text)
    (hroot : name.Name.is_root target = .ok true)
    (hsteps : ∀ k ∈ c.catalog.keys.val, AllowedRootStep c now k (entry k))
    (k : descriptor.Key) (rest : List descriptor.Key) (i : Std.Usize)
    (out : alloc.vec.Vec name.Text)
    (hdrop : c.catalog.keys.val.drop i.val = k :: rest)
    (hroom : out.val.length + (k :: rest).length < UScalarTy.Usize.size) :
    ∃ (out' : alloc.vec.Vec name.Text) (j : Std.Usize),
      j.val = i.val + 1 ∧
      out'.val = out.val ++ (match entry k with | none => [] | some y => [y]) ∧
      (fun st => client.Client.allowed_keys_loop0.body c target now st.1 st.2) (out, i) =
        .ok (.cont (out', j)) := by
  have hi_len : i.val < c.catalog.keys.val.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hi_cond : i < Slice.len c.catalog.keys := hi_len
  have hidx : Slice.index_usize c.catalog.keys i = .ok k :=
    drop_index c.catalog.keys i k rest hdrop
  have hi_room : i.val + 1 < UScalarTy.Usize.size := by
    have := c.catalog.keys.bound; omega
  let j : Std.Usize := ⟨i.val + 1, hi_room⟩
  have hj : j.val = i.val + 1 := rfl
  have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := addOneOk i hi_room
  have hpushroom : out.val.length + 1 < UScalarTy.Usize.size := by
    simp only [List.length_cons] at hroom; omega
  have hmem : k ∈ c.catalog.keys.val := List.mem_of_mem_drop (by rw [hdrop]; simp)
  rcases hsteps k hmem with ⟨domain, hdom, hcase⟩
  rcases hcase with ⟨hempty, ho⟩ | ⟨hne, htrue⟩ | ⟨hne, hfalse⟩
  · rw [ho]
    have hsliceEmpty : core.slice.Slice.is_empty domain = .ok true := by
      rw [Primitives.slice_is_empty_exact]; simp [hempty]
    refine ⟨out, j, hj, by simp, ?_⟩
    simp [client.Client.allowed_keys_loop0.body, descriptor.Catalog.impl.keys,
      alloc.vec.Vec.deref_eq, hi_cond, hidx, hdom, hsliceEmpty, hroot, hadd]
  · rw [htrue.2]
    have hsliceEmpty : core.slice.Slice.is_empty domain = .ok false := by
      rw [Primitives.slice_is_empty_exact]; simp [hne]
    have hclone := textClone k.permission.key
    have hpush := alloc.vec.Vec.push_of_lt out k.permission.key hpushroom
    refine ⟨⟨out.val ++ [k.permission.key], by simpa using hpushroom⟩, j, hj,
      by simp, ?_⟩
    simp [client.Client.allowed_keys_loop0.body, descriptor.Catalog.impl.keys,
      alloc.vec.Vec.deref_eq, hi_cond, hidx, hdom, hsliceEmpty,
      hroot, htrue.1, hclone, hpush, hadd]
  · rw [hfalse.2]
    have hsliceEmpty : core.slice.Slice.is_empty domain = .ok false := by
      rw [Primitives.slice_is_empty_exact]; simp [hne]
    refine ⟨out, j, hj, by simp, ?_⟩
    simp [client.Client.allowed_keys_loop0.body, descriptor.Catalog.impl.keys,
      alloc.vec.Vec.deref_eq, hi_cond, hidx, hdom, hsliceEmpty,
      hroot, hfalse.1, hadd]

private theorem allowed_keys_loop1_step (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp) (entry : descriptor.Key → Option name.Text)
    (hroot : name.Name.is_root target = .ok false)
    (hsteps : ∀ k ∈ c.catalog.keys.val, AllowedResourceStep c target now k (entry k))
    (k : descriptor.Key) (rest : List descriptor.Key) (i : Std.Usize)
    (out : alloc.vec.Vec name.Text)
    (hdrop : c.catalog.keys.val.drop i.val = k :: rest)
    (hroom : out.val.length + (k :: rest).length < UScalarTy.Usize.size) :
    ∃ (out' : alloc.vec.Vec name.Text) (j : Std.Usize),
      j.val = i.val + 1 ∧
      out'.val = out.val ++ (match entry k with | none => [] | some y => [y]) ∧
      allowed_keys_loop1_body c target now (out, i) = .ok (.cont (out', j)) := by
  have hi_len : i.val < c.catalog.keys.val.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hi_cond : i < Slice.len c.catalog.keys := hi_len
  have hidx : Slice.index_usize c.catalog.keys i = .ok k :=
    drop_index c.catalog.keys i k rest hdrop
  have hi_room : i.val + 1 < UScalarTy.Usize.size := by
    have := c.catalog.keys.bound; omega
  let j : Std.Usize := ⟨i.val + 1, hi_room⟩
  have hj : j.val = i.val + 1 := rfl
  have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := addOneOk i hi_room
  have hpushroom : out.val.length + 1 < UScalarTy.Usize.size := by
    simp only [List.length_cons] at hroom; omega
  have hmem : k ∈ c.catalog.keys.val := List.mem_of_mem_drop (by rw [hdrop]; simp)
  rcases hsteps k hmem with ⟨domain, hdom, hcase⟩
  rcases hcase with ⟨hempty, ho⟩ | ⟨hne, hinner⟩
  · rw [ho]
    have hsliceEmpty : core.slice.Slice.is_empty domain = .ok true := by
      rw [Primitives.slice_is_empty_exact]; simp [hempty]
    refine ⟨out, j, hj, by simp, ?_⟩
    simp [allowed_keys_loop1_body, client.Client.allowed_keys_loop1.body, descriptor.Catalog.impl.keys,
      alloc.vec.Vec.deref_eq, hi_cond, hidx, hdom, hsliceEmpty, hroot, hadd]
  · rcases hinner with ⟨hreach, ho⟩ | ⟨hreach, hscopeInner⟩
    · rw [ho]
      have hsliceEmpty : core.slice.Slice.is_empty domain = .ok false := by
        rw [Primitives.slice_is_empty_exact]; simp [hne]
      refine ⟨out, j, hj, by simp, ?_⟩
      simp [allowed_keys_loop1_body, client.Client.allowed_keys_loop1.body, descriptor.Catalog.impl.keys,
        alloc.vec.Vec.deref_eq, hi_cond, hidx, hdom, hsliceEmpty, hroot, hreach, hadd]
    · rcases hscopeInner with ⟨hscope, ho⟩ | ⟨hscope, ho⟩
      · rw [ho]
        have hsliceEmpty : core.slice.Slice.is_empty domain = .ok false := by
          rw [Primitives.slice_is_empty_exact]; simp [hne]
        have hclone := textClone k.permission.key
        have hpush := alloc.vec.Vec.push_of_lt out k.permission.key hpushroom
        refine ⟨⟨out.val ++ [k.permission.key], by simpa using hpushroom⟩, j, hj,
          by simp, ?_⟩
        simp [allowed_keys_loop1_body, client.Client.allowed_keys_loop1.body, descriptor.Catalog.impl.keys,
          alloc.vec.Vec.deref_eq, hi_cond, hidx, hdom, hsliceEmpty, hroot, hreach, hscope,
          hclone, hpush, hadd]
      · rw [ho]
        have hsliceEmpty : core.slice.Slice.is_empty domain = .ok false := by
          rw [Primitives.slice_is_empty_exact]; simp [hne]
        refine ⟨out, j, hj, by simp, ?_⟩
        simp [allowed_keys_loop1_body, client.Client.allowed_keys_loop1.body, descriptor.Catalog.impl.keys,
          alloc.vec.Vec.deref_eq, hi_cond, hidx, hdom, hsliceEmpty, hroot, hreach, hscope,
          hadd]

theorem allowed_keys_root_exact (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp) (entry : descriptor.Key → Option name.Text)
    (hroot : name.Name.is_root target = .ok true)
    (hsteps : ∀ k ∈ c.catalog.keys.val, AllowedRootStep c now k (entry k)) :
    ∃ out, client.Client.allowed_keys c target now = .ok out ∧
      out.val = c.catalog.keys.val.filterMap entry := by
  let body : alloc.vec.Vec name.Text × Std.Usize →
      Result (ControlFlow (alloc.vec.Vec name.Text × Std.Usize)
        (alloc.vec.Vec name.Text)) :=
    fun st => client.Client.allowed_keys_loop0.body c target now st.1 st.2
  have hdrop : c.catalog.keys.val.drop (0 : Nat) = c.catalog.keys.val := by simp
  have hlen : (⟨0, by decide⟩ : Std.Usize).val + c.catalog.keys.val.length =
      c.catalog.keys.val.length := by simp
  have hroom : (alloc.vec.Vec.new name.Text).val.length +
      c.catalog.keys.val.length < UScalarTy.Usize.size := by
    simpa [alloc.vec.Vec.new_val] using c.catalog.keys.bound
  obtain ⟨out, run, hout⟩ := key_scan_run c.catalog.keys body entry
    (allowed_keys_loop0_hdone c target now)
    (fun k rest i out' hd hr => allowed_keys_loop0_step c target now entry hroot hsteps
      k rest i out' hd hr)
    c.catalog.keys.val (⟨0, by decide⟩ : Std.Usize) (alloc.vec.Vec.new name.Text)
    hdrop hlen hroom
  refine ⟨out, ?_, ?_⟩
  · unfold client.Client.allowed_keys
    simp only [hroot, ite_true, bind_ok]
    unfold client.Client.allowed_keys_loop0
    have hbound : c.catalog.keys.val.length + 1 ≤ LoopBound.steps
        ((alloc.vec.Vec.new name.Text, (⟨0, by decide⟩ : Std.Usize)) :
          alloc.vec.Vec name.Text × Std.Usize) := by
      change c.catalog.keys.val.length + 1 ≤ UScalarTy.Usize.size - 0
      have := c.catalog.keys.bound; omega
    exact run.iterate_eq hbound
  · simpa using hout

theorem allowed_keys_resource_exact (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp) (entry : descriptor.Key → Option name.Text)
    (hroot : name.Name.is_root target = .ok false)
    (hres : descriptor.Catalog.is_resource c.catalog target = .ok true)
    (hsteps : ∀ k ∈ c.catalog.keys.val, AllowedResourceStep c target now k (entry k)) :
    ∃ out, client.Client.allowed_keys c target now = .ok out ∧
      out.val = c.catalog.keys.val.filterMap entry := by
  obtain ⟨out, run, hout⟩ := key_scan_run c.catalog.keys
    (allowed_keys_loop1_body c target now) entry
    (allowed_keys_loop1_hdone c target now)
    (fun k rest i out' hd hr => allowed_keys_loop1_step c target now entry hroot hsteps
      k rest i out' hd hr)
    c.catalog.keys.val (⟨0, by decide⟩ : Std.Usize) (alloc.vec.Vec.new name.Text)
    (by simp) (by simp) (by
      simpa [alloc.vec.Vec.new_val] using c.catalog.keys.bound)
  refine ⟨out, ?_, ?_⟩
  · unfold client.Client.allowed_keys
    simp only [hroot, Bool.false_eq_true, ite_false, bind_ok, hres]
    rw [allowed_keys_loop1_eq]
    have hbound : c.catalog.keys.val.length + 1 ≤ LoopBound.steps
        ((alloc.vec.Vec.new name.Text, (⟨0, by decide⟩ : Std.Usize)) :
          alloc.vec.Vec name.Text × Std.Usize) := by
      change c.catalog.keys.val.length + 1 ≤ UScalarTy.Usize.size - 0
      have := c.catalog.keys.bound; omega
    exact run.iterate_eq hbound
  · simpa using hout

theorem allowed_keys_mem_iff (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp) (entry : descriptor.Key → Option name.Text)
    (out : alloc.vec.Vec name.Text)
    (_hout : client.Client.allowed_keys c target now = .ok out)
    (hrep : out.val = c.catalog.keys.val.filterMap entry) (x : name.Text) :
    x ∈ out.val ↔ ∃ k ∈ c.catalog.keys.val, entry k = some x := by
  rw [hrep, List.mem_filterMap]

theorem allowed_keys_exact (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp) (entry : descriptor.Key → Option name.Text)
    (hsteps : ∀ k ∈ c.catalog.keys.val,
      (name.Name.is_root target = .ok true ∧ AllowedRootStep c now k (entry k)) ∨
      (name.Name.is_root target = .ok false ∧
        descriptor.Catalog.is_resource c.catalog target = .ok true ∧
        AllowedResourceStep c target now k (entry k))) :
    ∃ out, client.Client.allowed_keys c target now = .ok out ∧
      out.val = c.catalog.keys.val.filterMap entry := by
  have hb := nameIsRoot target
  by_cases hdec : decide (target.segments.val = []) = true
  · have hroot : name.Name.is_root target = .ok true := by rw [hb]; simp [hdec]
    exact allowed_keys_root_exact c target now entry hroot
      (fun k hk => by
        rcases hsteps k hk with ⟨_, hs⟩ | ⟨hr, _, _⟩
        · exact hs
        · rw [hroot] at hr; simp at hr)
  · have hdecFalse : decide (target.segments.val = []) = false := by
      cases h : decide (target.segments.val = []) <;> simp_all
    have hrootFalse : name.Name.is_root target = .ok false := by rw [hb]; simp [hdecFalse]
    by_cases hres : descriptor.Catalog.is_resource c.catalog target = .ok true
    · exact allowed_keys_resource_exact c target now entry hrootFalse hres
        (fun k hk => by
          rcases hsteps k hk with ⟨hr, _⟩ | ⟨_, _, hs⟩
          · rw [hrootFalse] at hr; simp at hr
          · exact hs)
    · have hresFalse : descriptor.Catalog.is_resource c.catalog target = .ok false := by
        obtain ⟨b, hbeq, _⟩ := AuthzProof.Hierarchy.catalog_is_resource c.catalog target
        cases b with
        | true => exact (hres hbeq).elim
        | false => exact hbeq
      have hnil : c.catalog.keys.val = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro k hk
        rcases hsteps k hk with ⟨hr, _⟩ | ⟨_, hrt, _⟩
        · rw [hrootFalse] at hr; simp at hr
        · rw [hresFalse] at hrt; simp at hrt
      refine ⟨alloc.vec.Vec.new name.Text, ?_, ?_⟩
      · unfold client.Client.allowed_keys
        simp [hrootFalse, hresFalse]
      · simp [hnil]


private theorem textNe_ok (a b : name.Text) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b =
      Result.ok (decide (a ≠ b)) := by
  unfold core.cmp.PartialEq.ne.trait_default
  have he := textEquality a b
  simp only [he, bind_ok]
  by_cases hab : a = b <;> simp [hab] <;> rfl

-- ---------------------------------------------------------------------------
-- 2. Receive: exact single/multi accepted branches and total under bounds.

def SingleComplete (frame : client.Frame) (profile : context.Profile) : Prop :=
  frame.sent.val = 1 ∧ ∃ p : context.Projected,
    frame.contexts.val = [p] ∧ p.anchor.segments.val = [] ∧
    profile = .GrantShaped ∧ p.omitted = false

private theorem single_complete_expr_true (frame : client.Frame)
    (profile : context.Profile) (p : context.Projected)
    (hsent : frame.sent.val = 1) (hctx : frame.contexts.val = [p])
    (hroot : p.anchor.segments.val = []) (hprof : profile = .GrantShaped)
    (homit : p.omitted = false) :
    (if frame.sent = (⟨1, by decide⟩ : Std.Usize) then
      let i := alloc.vec.Vec.len frame.contexts
      if i = (⟨1, by decide⟩ : Std.Usize) then
        do
        let p1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice context.Projected) frame.contexts (⟨0, by decide⟩ : Std.Usize)
        let b ← name.Name.is_root p1.anchor
        if b then
          let b1 ← match profile with
                     | context.Profile.GrantShaped => Result.ok true
                     | context.Profile.ScopedClaims => Result.ok false
          if b1 then Result.ok (Bool.not p1.omitted) else Result.ok false
        else Result.ok false
      else Result.ok false
    else Result.ok false) = .ok true := by
  have hsentEq : frame.sent = (⟨1, by decide⟩ : Std.Usize) := UScalar.val_inj hsent
  have hlenEq : alloc.vec.Vec.len frame.contexts = (⟨1, by decide⟩ : Std.Usize) := by
    apply UScalar.val_inj
    show frame.contexts.val.length = 1
    rw [hctx]; simp
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice context.Projected)
      frame.contexts (⟨0, by decide⟩ : Std.Usize) = .ok p := by
    have hlt : (⟨0, by decide⟩ : Std.Usize).val < frame.contexts.val.length := by
      simp [hctx]
    simpa [hctx] using Slice.index_usize_of_lt frame.contexts
      (⟨0, by decide⟩ : Std.Usize) hlt
  have hrootOk : name.Name.is_root p.anchor = .ok true := by
    rw [nameIsRoot]; simp [hroot]
  have hnot : Bool.not p.omitted = true := by simp [homit]
  simp only [hsentEq, ite_true, hlenEq, hidx, bind_ok, hrootOk, hprof, hnot]

private theorem single_complete_expr_false (frame : client.Frame)
    (profile : context.Profile) (hnotsc : ¬ SingleComplete frame profile) :
    (if frame.sent = (⟨1, by decide⟩ : Std.Usize) then
      let i := alloc.vec.Vec.len frame.contexts
      if i = (⟨1, by decide⟩ : Std.Usize) then
        do
        let p1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice context.Projected) frame.contexts (⟨0, by decide⟩ : Std.Usize)
        let b ← name.Name.is_root p1.anchor
        if b then
          let b1 ← match profile with
                     | context.Profile.GrantShaped => Result.ok true
                     | context.Profile.ScopedClaims => Result.ok false
          if b1 then Result.ok (Bool.not p1.omitted) else Result.ok false
        else Result.ok false
      else Result.ok false
    else Result.ok false) = .ok false := by
  by_cases hsent : frame.sent.val = 1
  · have hsentEq : frame.sent = (⟨1, by decide⟩ : Std.Usize) := UScalar.val_inj hsent
    simp only [hsentEq, ite_true]
    cases hctx : frame.contexts.val with
    | nil =>
      have hlen : alloc.vec.Vec.len frame.contexts ≠ (⟨1, by decide⟩ : Std.Usize) := by
        intro h
        have hv := congrArg UScalar.val h
        simp [hctx] at hv
      simp [hlen]
    | cons p rest =>
      cases rest with
      | cons q rest' =>
        have hlen : alloc.vec.Vec.len frame.contexts ≠ (⟨1, by decide⟩ : Std.Usize) := by
          intro h
          have hv := congrArg UScalar.val h
          simp [hctx] at hv
        simp [hlen]
      | nil =>
        have hlenEq : alloc.vec.Vec.len frame.contexts = (⟨1, by decide⟩ : Std.Usize) := by
          apply UScalar.val_inj
          show frame.contexts.val.length = 1
          rw [hctx]; simp
        have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice context.Projected)
            frame.contexts (⟨0, by decide⟩ : Std.Usize) = .ok p := by
          have hlt : (⟨0, by decide⟩ : Std.Usize).val < frame.contexts.val.length := by
            simp [hctx]
          simpa [hctx] using Slice.index_usize_of_lt frame.contexts
            (⟨0, by decide⟩ : Std.Usize) hlt
        simp only [hlenEq, ite_true, hidx, bind_ok]
        have hroot := nameIsRoot p.anchor
        have hrootDec : decide (p.anchor.segments.val = []) = false → name.Name.is_root p.anchor = .ok false := by
          intro h; rw [hroot]; simp [h]
        have hrootTrue : decide (p.anchor.segments.val = []) = true → name.Name.is_root p.anchor = .ok true := by
          intro h; rw [hroot]; simp [h]
        by_cases hseg : decide (p.anchor.segments.val = []) = true
        · have hrootOk := hrootTrue hseg
          simp only [hrootOk]
          cases profile with
          | ScopedClaims =>
            simp
          | GrantShaped =>
            simp only []
            by_cases homit : p.omitted = false
            · have hnotb : Bool.not p.omitted = true := by simp [homit]
              simp [hnotb]
              exact (hnotsc ⟨hsent, p, hctx, by simpa using hseg, rfl, homit⟩).elim
            · have homitTrue : p.omitted = true := by
                cases hp : p.omitted <;> simp_all
              have hnotb : Bool.not p.omitted = false := by simp [homitTrue]
              simp [hnotb]
        · have hsegFalse : decide (p.anchor.segments.val = []) = false := by
            cases h : decide (p.anchor.segments.val = []) <;> simp_all
          have hrootFalse := hrootDec hsegFalse
          simp [hrootFalse]
  · have hsentNe : frame.sent ≠ (⟨1, by decide⟩ : Std.Usize) := by
      intro h
      have hv := congrArg UScalar.val h
      exact hsent hv
    simp [hsentNe]

theorem receive_single_complete_exact
    (self : client.Client) (frame : client.Frame) (stamp : context.Stamp)
    (profile : context.Profile) (sent : Std.Usize)
    (p : context.Projected)
    (hsentEq : frame.sent = (⟨1, by decide⟩ : Std.Usize))
    (hlenEq : alloc.vec.Vec.len frame.contexts = (⟨1, by decide⟩ : Std.Usize))
    (hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice context.Projected)
      frame.contexts (⟨0, by decide⟩ : Std.Usize) = .ok p)
    (hroot : name.Name.is_root p.anchor = .ok true)
    (hprof : profile = .GrantShaped)
    (homit : Bool.not p.omitted = true)
    (hist : alloc.vec.Vec client.Frame)
    (hpush : alloc.vec.Vec.push (alloc.vec.Vec.new client.Frame) frame = .ok hist)
    (discarded : Std.Usize)
    (hdisc : client.sat_sub sent (alloc.vec.Vec.len frame.contexts) = .ok discarded)
    (refresh : client.RefreshAction) (self' : client.Client)
    (hrefresh : client.Client.etag_refresh
      { self with subject := some stamp.subject, floor := some stamp.token, history := hist }
      stamp = .ok (refresh, self')) :
    client.Client.receive_single self frame stamp profile sent =
      .ok ({ accepted := true, completed := true, refresh := refresh,
             discarded_contexts := discarded }, self') := by
  have hsclone := textClone stamp.subject
  have htclone := textClone stamp.token
  have hdisc' : client.sat_sub sent (⟨1, by decide⟩ : Std.Usize) = .ok discarded := by
    simpa [hlenEq] using hdisc
  have homitFalse : p.omitted = false := by cases hp : p.omitted <;> simp_all
  unfold client.Client.receive_single
  simp [hsentEq, hlenEq, hidx, hroot, hprof, homitFalse, hpush,
    hsclone, htclone, hdisc', hrefresh]

theorem receive_single_sent_incomplete_exact
    (self : client.Client) (frame : client.Frame) (stamp : context.Stamp)
    (profile : context.Profile) (sent : Std.Usize)
    (hsentNe : frame.sent ≠ (⟨1, by decide⟩ : Std.Usize))
    (discarded : Std.Usize)
    (hdisc : client.sat_sub sent (alloc.vec.Vec.len frame.contexts) = .ok discarded)
    (refresh : client.RefreshAction) (self' : client.Client)
    (hrefresh : client.Client.etag_refresh
      { self with subject := self.subject, floor := self.floor,
                  history := alloc.vec.Vec.new client.Frame }
      stamp = .ok (refresh, self')) :
    client.Client.receive_single self frame stamp profile sent =
      .ok ({ accepted := true, completed := true, refresh := refresh,
             discarded_contexts := discarded }, self') := by
  unfold client.Client.receive_single
  simp [hsentNe, hdisc, hrefresh]

theorem receive_single_profile_incomplete_exact
    (self : client.Client) (frame : client.Frame) (stamp : context.Stamp)
    (sent : Std.Usize) (p : context.Projected)
    (hsentEq : frame.sent = (⟨1, by decide⟩ : Std.Usize))
    (hlenEq : alloc.vec.Vec.len frame.contexts = (⟨1, by decide⟩ : Std.Usize))
    (hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice context.Projected)
      frame.contexts (⟨0, by decide⟩ : Std.Usize) = .ok p)
    (hroot : name.Name.is_root p.anchor = .ok true)
    (discarded : Std.Usize)
    (hdisc : client.sat_sub sent (alloc.vec.Vec.len frame.contexts) = .ok discarded)
    (refresh : client.RefreshAction) (self' : client.Client)
    (hrefresh : client.Client.etag_refresh
      { self with subject := self.subject, floor := self.floor,
                  history := alloc.vec.Vec.new client.Frame }
      stamp = .ok (refresh, self')) :
    client.Client.receive_single self frame stamp (context.Profile.ScopedClaims) sent =
      .ok ({ accepted := true, completed := true, refresh := refresh,
             discarded_contexts := discarded }, self') := by
  have hdisc' : client.sat_sub sent (⟨1, by decide⟩ : Std.Usize) = .ok discarded := by
    simpa [hlenEq] using hdisc
  unfold client.Client.receive_single
  simp [hsentEq, hlenEq, hidx, hroot, hdisc', hrefresh]

theorem receive_single_omit_incomplete_exact
    (self : client.Client) (frame : client.Frame) (stamp : context.Stamp)
    (sent : Std.Usize) (p : context.Projected)
    (hsentEq : frame.sent = (⟨1, by decide⟩ : Std.Usize))
    (hlenEq : alloc.vec.Vec.len frame.contexts = (⟨1, by decide⟩ : Std.Usize))
    (hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice context.Projected)
      frame.contexts (⟨0, by decide⟩ : Std.Usize) = .ok p)
    (hroot : name.Name.is_root p.anchor = .ok true)
    (homit : Bool.not p.omitted = false)
    (discarded : Std.Usize)
    (hdisc : client.sat_sub sent (alloc.vec.Vec.len frame.contexts) = .ok discarded)
    (refresh : client.RefreshAction) (self' : client.Client)
    (hrefresh : client.Client.etag_refresh
      { self with subject := self.subject, floor := self.floor,
                  history := alloc.vec.Vec.new client.Frame }
      stamp = .ok (refresh, self')) :
    client.Client.receive_single self frame stamp context.Profile.GrantShaped sent =
      .ok ({ accepted := true, completed := true, refresh := refresh,
             discarded_contexts := discarded }, self') := by
  have hdisc' : client.sat_sub sent (⟨1, by decide⟩ : Std.Usize) = .ok discarded := by
    simpa [hlenEq] using hdisc
  have homitTrue : p.omitted = true := by cases hp : p.omitted <;> simp_all
  unfold client.Client.receive_single
  simp [hsentEq, hlenEq, hidx, hroot, homitTrue, hdisc', hrefresh]


theorem receive_multi_subject_change_some_exact
    (self : client.Client) (frame : client.Frame) (stamp : context.Stamp)
    (sent : Std.Usize) (value inc : Std.U64) (gen' : alloc.vec.Vec Std.U8)
    (hgenval : client.generation_value self.generation =
      .ok (some value))
    (hlt : value.val < 9007199254740991)
    (hinc : value + (⟨1, by decide⟩ : Std.U64) = Result.ok inc)
    (hbytes : client.generation_bytes inc = .ok gen')
    (discarded : Std.Usize)
    (hdisc : client.sat_sub sent (alloc.vec.Vec.len frame.contexts) = .ok discarded)
    (hist : alloc.vec.Vec client.Frame)
    (hpush : alloc.vec.Vec.push (alloc.vec.Vec.new client.Frame) frame = .ok hist)
    (trimmed : alloc.vec.Vec client.Frame)
    (htrim : client.trim_history hist = .ok trimmed)
    (refresh : client.RefreshAction) (self' : client.Client)
    (hrefresh : client.Client.etag_refresh
      { self with generation := gen', subject := some stamp.subject,
                  floor := some stamp.token, history := trimmed } stamp = .ok (refresh, self')) :
    client.Client.receive_multi self frame stamp true sent =
      .ok ({ accepted := true, completed := true, refresh := refresh,
             discarded_contexts := discarded }, self') := by
  have hsclone := textClone stamp.subject
  have htclone := textClone stamp.token
  have hmax : client.max_generation = .ok (⟨9007199254740991, by decide⟩ : Std.U64) := rfl
  have hcmp : value < (⟨9007199254740991, by decide⟩ : Std.U64) := hlt
  unfold client.Client.receive_multi
  simp [alloc.vec.Vec.deref_eq, hdisc, hpush, hsclone, htclone, hgenval, hmax, hcmp,
    hinc, hbytes, htrim, hrefresh]

theorem receive_multi_subject_change_none_exact
    (self : client.Client) (frame : client.Frame) (stamp : context.Stamp)
    (sent : Std.Usize) (inc : Std.U64) (gen' : alloc.vec.Vec Std.U8)
    (hgenval : client.generation_value self.generation = .ok none)
    (hinc : (⟨0, by decide⟩ : Std.U64) + (⟨1, by decide⟩ : Std.U64) = Result.ok inc)
    (hbytes : client.generation_bytes inc = .ok gen')
    (discarded : Std.Usize)
    (hdisc : client.sat_sub sent (alloc.vec.Vec.len frame.contexts) = .ok discarded)
    (hist : alloc.vec.Vec client.Frame)
    (hpush : alloc.vec.Vec.push (alloc.vec.Vec.new client.Frame) frame = .ok hist)
    (trimmed : alloc.vec.Vec client.Frame)
    (htrim : client.trim_history hist = .ok trimmed)
    (refresh : client.RefreshAction) (self' : client.Client)
    (hrefresh : client.Client.etag_refresh
      { self with generation := gen', subject := some stamp.subject,
                  floor := some stamp.token, history := trimmed } stamp = .ok (refresh, self')) :
    client.Client.receive_multi self frame stamp true sent =
      .ok ({ accepted := true, completed := true, refresh := refresh,
             discarded_contexts := discarded }, self') := by
  have hsclone := textClone stamp.subject
  have htclone := textClone stamp.token
  have hmax : client.max_generation = .ok (⟨9007199254740991, by decide⟩ : Std.U64) := rfl
  have hzero : (⟨0, by decide⟩ : Std.U64) < (⟨9007199254740991, by decide⟩ : Std.U64) := by
    show 0 < 9007199254740991; decide
  unfold client.Client.receive_multi
  simp [alloc.vec.Vec.deref_eq, hdisc, hpush, hsclone, htclone, hgenval, hmax, hzero,
    hinc, hbytes, htrim, hrefresh]

theorem receive_multi_subject_change_exhausted_exact
    (self : client.Client) (frame : client.Frame) (stamp : context.Stamp)
    (sent : Std.Usize) (value : Std.U64)
    (hgenval : client.generation_value self.generation =
      .ok (some value))
    (hge : 9007199254740991 ≤ value.val)
    (discarded : Std.Usize)
    (hdisc : client.sat_sub sent (alloc.vec.Vec.len frame.contexts) = .ok discarded)
    (hist : alloc.vec.Vec client.Frame)
    (hpush : alloc.vec.Vec.push (alloc.vec.Vec.new client.Frame) frame = .ok hist)
    (trimmed : alloc.vec.Vec client.Frame)
    (htrim : client.trim_history hist = .ok trimmed)
    (refresh : client.RefreshAction) (self' : client.Client)
    (hrefresh : client.Client.etag_refresh
      { self with generation := self.generation, subject := some stamp.subject,
                  floor := some stamp.token, history := trimmed } stamp = .ok (refresh, self')) :
    client.Client.receive_multi self frame stamp true sent =
      .ok ({ accepted := true, completed := true, refresh := refresh,
             discarded_contexts := discarded }, self') := by
  have hsclone := textClone stamp.subject
  have htclone := textClone stamp.token
  have hmax : client.max_generation = .ok (⟨9007199254740991, by decide⟩ : Std.U64) := rfl
  have hnotlt : ¬ value < (⟨9007199254740991, by decide⟩ : Std.U64) := by
    show ¬ value.val < 9007199254740991; omega
  unfold client.Client.receive_multi
  simp [alloc.vec.Vec.deref_eq, hdisc, hpush, hsclone, htclone, hgenval, hmax, hnotlt,
    htrim, hrefresh]

theorem receive_multi_same_none_exact
    (self : client.Client) (frame : client.Frame) (stamp : context.Stamp)
    (sent : Std.Usize)
    (hsubject : self.subject = none)
    (discarded : Std.Usize)
    (hdisc : client.sat_sub sent (alloc.vec.Vec.len frame.contexts) = .ok discarded)
    (pushed : alloc.vec.Vec client.Frame)
    (hpush : alloc.vec.Vec.push self.history frame = .ok pushed)
    (trimmed : alloc.vec.Vec client.Frame)
    (htrim : client.trim_history pushed = .ok trimmed)
    (refresh : client.RefreshAction) (self' : client.Client)
    (hrefresh : client.Client.etag_refresh
      { self with subject := some stamp.subject, floor := some stamp.token,
                  history := trimmed } stamp = .ok (refresh, self')) :
    client.Client.receive_multi self frame stamp false sent =
      .ok ({ accepted := true, completed := true, refresh := refresh,
             discarded_contexts := discarded }, self') := by
  have hsclone := textClone stamp.subject
  have htclone := textClone stamp.token
  unfold client.Client.receive_multi
  simp [hsubject, hdisc, hpush, hsclone, htclone, htrim, hrefresh]

theorem receive_multi_same_some_exact
    (self : client.Client) (frame : client.Frame) (stamp : context.Stamp)
    (sent : Std.Usize) (subj : name.Text)
    (hsubject : self.subject = some subj)
    (discarded : Std.Usize)
    (hdisc : client.sat_sub sent (alloc.vec.Vec.len frame.contexts) = .ok discarded)
    (pushed : alloc.vec.Vec client.Frame)
    (hpush : alloc.vec.Vec.push self.history frame = .ok pushed)
    (trimmed : alloc.vec.Vec client.Frame)
    (htrim : client.trim_history pushed = .ok trimmed)
    (refresh : client.RefreshAction) (self' : client.Client)
    (hrefresh : client.Client.etag_refresh
      { self with subject := self.subject, floor := some stamp.token,
                  history := trimmed } stamp = .ok (refresh, self')) :
    client.Client.receive_multi self frame stamp false sent =
      .ok ({ accepted := true, completed := true, refresh := refresh,
             discarded_contexts := discarded }, self') := by
  have htclone := textClone stamp.token
  have hrefresh' : client.Client.etag_refresh
      { self with subject := some subj, floor := some stamp.token, history := trimmed }
      stamp = .ok (refresh, self') := by
    simpa [hsubject] using hrefresh
  unfold client.Client.receive_multi
  simp [hsubject, hdisc, hpush, htclone, htrim, hrefresh']


theorem receive_accept_single_exact (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp) (service : name.Text)
    (b f : Bool)
    (r : client.Receipt) (self' : client.Client)
    (contexts : alloc.vec.Vec context.Projected)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = some service)
    (htoken : resp.stamp.token.val ≠ [])
    (hsubject : resp.stamp.subject.val ≠ [])
    (hetag : resp.stamp.descriptor_etag.val ≠ [])
    (hsame : resp.stamp.service = service)
    (hticket : resp.stamp.service = t.service)
    (hprofile : client.profile_within resp.profile t.maximum = .ok true)
    (hlive : client.timestamp_after resp.stamp.expires now = .ok true)
    (hsmall : resp.contexts.val.length ≤ 4096)
    (hgoodkeys : client.valid_key_sets resp.key_sets = .ok true)
    (hnocollide : client.response_context_collision resp.contexts = .ok false)
    (hsubjchange : client.subject_changed c.subject resp.stamp.subject = .ok b)
    (hfloor : client.multi_floor_ok b c.floor t.floor resp.stamp.token = .ok f)
    (hsingle : c.retention = .Single)
    (hexpand : client.expanded_contexts c.catalog resp.key_sets resp.profile resp.contexts =
      .ok contexts)
    (hrecv : client.Client.receive_single { c with pending := false }
      { stamp := resp.stamp, profile := resp.profile, contexts := contexts,
        sent := resp.contexts.len }
      resp.stamp resp.profile resp.contexts.len = .ok (r, self')) :
    client.Client.receive c t resp now = .ok (r, self') := by
  unfold client.Client.receive
  have hsome : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  have htok : name.Text.is_empty resp.stamp.token = .ok false := by
    rw [textIsEmpty]; simp [htoken]
  have hsub : name.Text.is_empty resp.stamp.subject = .ok false := by
    rw [textIsEmpty]; simp [hsubject]
  have htag : name.Text.is_empty resp.stamp.descriptor_etag = .ok false := by
    rw [textIsEmpty]; simp [hetag]
  have hsameRes : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      resp.stamp.service service = .ok false := by rw [textNe_ok]; simp [hsame]
  have hsameTicket : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      resp.stamp.service t.service = .ok false := by rw [textNe_ok]; simp [hticket]
  have hmax : client.max_contexts = .ok (⟨4096, by decide⟩ : Std.Usize) := rfl
  have hnotgt : ¬ (alloc.vec.Vec.len resp.contexts > (⟨4096, by decide⟩ : Std.Usize)) := by
    show ¬ 4096 < resp.contexts.val.length; omega
  have him : client.is_multi_retention c.retention = .ok false := by
    simp [client.is_multi_retention, hsingle]
  have hsingleRet : client.is_single_retention c.retention = .ok true := by
    simp [client.is_single_retention, hsingle]
  simp only [hconsumed, Bool.false_eq_true, ite_false, bind_ok, hcurrent, hsome,
    textClone, htok, hsub, htag, hsameRes, hsameTicket, hprofile, hlive, hmax,
    hnotgt, hgoodkeys, hnocollide, alloc.vec.Vec.deref_eq, hsubjchange,
    optTextClone c.floor, him, ite_true, hsingleRet, hfloor]
  simp only [hexpand, bind_ok, hrecv]

theorem receive_accept_multi_exact (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp) (service : name.Text)
    (b : Bool)
    (r : client.Receipt) (self' : client.Client)
    (contexts : alloc.vec.Vec context.Projected)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = some service)
    (htoken : resp.stamp.token.val ≠ [])
    (hsubject : resp.stamp.subject.val ≠ [])
    (hetag : resp.stamp.descriptor_etag.val ≠ [])
    (hsame : resp.stamp.service = service)
    (hticket : resp.stamp.service = t.service)
    (hprofile : client.profile_within resp.profile t.maximum = .ok true)
    (hlive : client.timestamp_after resp.stamp.expires now = .ok true)
    (hsmall : resp.contexts.val.length ≤ 4096)
    (hgoodkeys : client.valid_key_sets resp.key_sets = .ok true)
    (hnocollide : client.response_context_collision resp.contexts = .ok false)
    (hsubjchange : client.subject_changed c.subject resp.stamp.subject = .ok b)
    (hfloor : client.multi_floor_ok b c.floor t.floor resp.stamp.token = .ok true)
    (hmulti : c.retention = .Multi)
    (hexpand : client.expanded_contexts c.catalog resp.key_sets resp.profile resp.contexts =
      .ok contexts)
    (hrecv : client.Client.receive_multi { c with pending := false }
      { stamp := resp.stamp, profile := resp.profile, contexts := contexts,
        sent := resp.contexts.len }
      resp.stamp b resp.contexts.len = .ok (r, self')) :
    client.Client.receive c t resp now = .ok (r, self') := by
  unfold client.Client.receive
  have hsome : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  have htok : name.Text.is_empty resp.stamp.token = .ok false := by
    rw [textIsEmpty]; simp [htoken]
  have hsub : name.Text.is_empty resp.stamp.subject = .ok false := by
    rw [textIsEmpty]; simp [hsubject]
  have htag : name.Text.is_empty resp.stamp.descriptor_etag = .ok false := by
    rw [textIsEmpty]; simp [hetag]
  have hsameRes : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      resp.stamp.service service = .ok false := by rw [textNe_ok]; simp [hsame]
  have hsameTicket : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      resp.stamp.service t.service = .ok false := by rw [textNe_ok]; simp [hticket]
  have hmax : client.max_contexts = .ok (⟨4096, by decide⟩ : Std.Usize) := rfl
  have hnotgt : ¬ (alloc.vec.Vec.len resp.contexts > (⟨4096, by decide⟩ : Std.Usize)) := by
    show ¬ 4096 < resp.contexts.val.length; omega
  have him : client.is_multi_retention c.retention = .ok true := by
    simp [client.is_multi_retention, hmulti]
  have hsingleRet : client.is_single_retention c.retention = .ok false := by
    simp [client.is_single_retention, hmulti]
  simp only [hconsumed, Bool.false_eq_true, ite_false, bind_ok, hcurrent, hsome,
    textClone, htok, hsub, htag, hsameRes, hsameTicket, hprofile, hlive, hmax,
    hnotgt, hgoodkeys, hnocollide, alloc.vec.Vec.deref_eq, hsubjchange,
    optTextClone c.floor, him, ite_true, hfloor, hsingleRet]
  simp only [hexpand, bind_ok, hrecv]


-- ---------------------------------------------------------------------------
-- 3. Offer: batch-present, PartialSuccess.Always branches.

private theorem method_set_batch_always (m : descriptor.Method)
    (d : descriptor.Disposition) (batch : descriptor.Batch)
    (hd : m.disposition = d) (hb : m.batch = some batch)
    (hp : batch.partial = .Always) :
    { rpc := m.rpc, input := m.input, disposition := d, effect := m.effect,
      requirements := m.requirements, address := m.address,
      batch := some { batch with «partial» := descriptor.PartialSuccess.Always },
      item_filter := m.item_filter, server_streaming := m.server_streaming,
      writer := m.writer } = m := by
  cases m with
  | mk rpc input disposition effect requirements address mbatch item_filter server_streaming writer =>
    simp only at hd hb hp
    subst hd
    subst hb
    cases batch with
    | mk items parent hoisted p =>
      simp only at hp
      subst hp
      rfl

theorem offer_with_aliases_always_partial_defer_branch
    (c : client.Client) (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (batch : descriptor.Batch)
    (plan : request.Plan) (op : client.Verdict)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdisp : method.disposition = .Requirements)
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hinvalid : plan.invalid = false)
    (hbatch : method.batch = some batch)
    (hbp : batch.partial = .Always)
    (hempty : plan.operation.val ≠ [])
    (heval : client.Client.evaluate_checks c method plan.operation ceiling now = .ok op)
    (hdefer : op = .Defer) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic .Defer)) := by
  have hupd := method_set_batch_always method .Requirements batch hdisp hbatch hbp
  have hne : alloc.vec.Vec.is_empty plan.operation = .ok false := by
    simp [alloc.vec.Vec.is_empty, hempty]
  have hdeq : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq op .Defer = .ok true := by
    subst hdefer; rfl
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, havail, Primitives.branch_exact,
    hdisp, hdeny, hbind, hinvalid, hbatch, hbp, hupd, hne, heval, hdeq]

theorem offer_with_aliases_always_partial_success_branch
    (c : client.Client) (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (batch : descriptor.Batch)
    (plan : request.Plan) (op : client.Verdict)
    (items : alloc.vec.Vec client.Verdict)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdisp : method.disposition = .Requirements)
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hinvalid : plan.invalid = false)
    (hbatch : method.batch = some batch)
    (hbp : batch.partial = .Always)
    (hempty : plan.operation.val ≠ [])
    (heval : client.Client.evaluate_checks c method plan.operation ceiling now = .ok op)
    (hnotdefer : op ≠ .Defer)
    (hnotdeny : op ≠ .DenyPolicy)
    (hnotceil : op ≠ .DenyCeiling)
    (hitems : plan.items.val ≠ [])
    (hitemVerdicts : client.Client.partial_item_verdicts c method plan op ceiling now =
      .ok items) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Partial op items)) := by
  have hupd := method_set_batch_always method .Requirements batch hdisp hbatch hbp
  have hne : alloc.vec.Vec.is_empty plan.operation = .ok false := by
    simp [alloc.vec.Vec.is_empty, hempty]
  have hni : alloc.vec.Vec.is_empty plan.items = .ok false := by
    simp [alloc.vec.Vec.is_empty, hitems]
  have hdeq : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq op .Defer = .ok false := by
    cases op with
    | Defer => exact (hnotdefer rfl).elim
    | Allow => rfl
    | DenyPolicy => exact (hnotdeny rfl).elim
    | Conditional => rfl
    | Unloaded => rfl
    | DenyCeiling => exact (hnotceil rfl).elim
  have hpeq : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq op .DenyPolicy = .ok false := by
    cases op with
    | Defer => exact (hnotdefer rfl).elim
    | Allow => rfl
    | DenyPolicy => exact (hnotdeny rfl).elim
    | Conditional => rfl
    | Unloaded => rfl
    | DenyCeiling => exact (hnotceil rfl).elim
  have hceq : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq op .DenyCeiling = .ok false := by
    cases op with
    | Defer => exact (hnotdefer rfl).elim
    | Allow => rfl
    | DenyPolicy => exact (hnotdeny rfl).elim
    | Conditional => rfl
    | Unloaded => rfl
    | DenyCeiling => exact (hnotceil rfl).elim
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, havail, Primitives.branch_exact,
    hdisp, hdeny, hbind, hinvalid, hbatch, hbp, hupd, hne, heval,
    hdeq, hpeq, hceq, hni, hitemVerdicts]

theorem offer_with_aliases_always_operation_empty_exact
    (c : client.Client) (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (batch : descriptor.Batch)
    (plan : request.Plan)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdisp : method.disposition = .Requirements)
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hinvalid : plan.invalid = false)
    (hbatch : method.batch = some batch)
    (hbp : batch.partial = .Always)
    (hempty : plan.operation.val = [])
    (hitems : plan.items.val = []) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic .Defer)) := by
  have hupd := method_set_batch_always method .Requirements batch hdisp hbatch hbp
  have he : alloc.vec.Vec.is_empty plan.operation = .ok true := by
    simp [alloc.vec.Vec.is_empty, hempty]
  have hi : alloc.vec.Vec.is_empty plan.items = .ok true := by
    simp [alloc.vec.Vec.is_empty, hitems]
  have h1 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .Allow .Defer = .ok false := rfl
  have h2 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .Allow .DenyPolicy = .ok false := rfl
  have h3 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .Allow .DenyCeiling = .ok false := rfl
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, havail, Primitives.branch_exact,
    hdisp, hdeny, hbind, hinvalid, hbatch, hbp, hupd, he, hi, h1, h2, h3]


-- ---------------------------------------------------------------------------
-- 4. usable_methods without pointwise UsableStep: discharge from helper totals.

private theorem usable_methods_exact_of_step_exists
    (c : client.Client) (scope : Option name.Name) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp)
    (hstep : ∀ m ∈ c.catalog.methods.val,
      ∃ o, ClientComplete.UsableStep c scope ceiling now m o) :
    ∃ out, client.Client.usable_methods c scope ceiling now = .ok out ∧
      ∃ entry : descriptor.Method → Option client.UsableMethod,
        out.val = c.catalog.methods.val.filterMap entry ∧
        (∀ m ∈ c.catalog.methods.val,
          ClientComplete.UsableStep c scope ceiling now m (entry m)) := by
  classical
  let entry : descriptor.Method → Option client.UsableMethod := fun m =>
    if h : m ∈ c.catalog.methods.val then Classical.choose (hstep m h) else none
  have hentry : ∀ m ∈ c.catalog.methods.val,
      ClientComplete.UsableStep c scope ceiling now m (entry m) := by
    intro m hm
    simp only [entry, dite_eq_left hm]
    exact Classical.choose_spec (hstep m hm)
  obtain ⟨out, hout, hval⟩ := ClientComplete.usable_methods_exact c scope ceiling now entry hentry
  exact ⟨out, hout, entry, hval, hentry⟩

theorem usable_methods_exact_scope_none
    (c : client.Client) (ceiling : policy.Ceiling) (now : freshness.Timestamp)
    (hrootTotal : ∀ m ∈ c.catalog.methods.val,
      m.disposition = .Requirements →
      ∃ r, client.Client.method_usable_at_root c m now
        (alloc.vec.Vec.new domain.Region) = .ok r) :
    ∃ out, client.Client.usable_methods c none ceiling now = .ok out ∧
      ∃ entry : descriptor.Method → Option client.UsableMethod,
        out.val = c.catalog.methods.val.filterMap entry ∧
        (∀ m ∈ c.catalog.methods.val,
          ClientComplete.UsableStep c none ceiling now m (entry m)) := by
  apply usable_methods_exact_of_step_exists c none ceiling now
  intro m hm
  obtain ⟨av, hav⟩ := ClientComplete.availability_total m ceiling
  cases av with
  | Err e => exact ⟨none, Or.inl ⟨e, hav, rfl⟩⟩
  | Ok u =>
    cases u
    cases hdisp : m.disposition with
    | Unimplemented =>
      exact ⟨none, Or.inr ⟨hav, by simp [hdisp]⟩⟩
    | Undeclared =>
      exact ⟨none, Or.inr ⟨hav, by simp [hdisp]⟩⟩
    | HandlerPolicy p =>
      exact ⟨some { rpc := m.rpc, regions := alloc.vec.Vec.new domain.Region },
        Or.inr ⟨hav, by simp [hdisp]⟩⟩
    | Requirements =>
      obtain ⟨res, hres⟩ := hrootTotal m hm hdisp
      obtain ⟨b, regions⟩ := res
      cases b with
      | true =>
        exact ⟨some { rpc := m.rpc, regions := regions },
          Or.inr ⟨hav, by simp [hdisp, hres]⟩⟩
      | false =>
        exact ⟨none, Or.inr ⟨hav, by simp [hdisp, hres]⟩⟩

theorem usable_methods_exact_scope_some
    (c : client.Client) (chosen : name.Name) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp)
    (hscopeTotal : ∀ m ∈ c.catalog.methods.val,
      m.disposition = .Requirements →
      ∃ b, client.Client.method_usable_at_scope c m chosen now = .ok b) :
    ∃ out, client.Client.usable_methods c (some chosen) ceiling now = .ok out ∧
      ∃ entry : descriptor.Method → Option client.UsableMethod,
        out.val = c.catalog.methods.val.filterMap entry ∧
        (∀ m ∈ c.catalog.methods.val,
          ClientComplete.UsableStep c (some chosen) ceiling now m (entry m)) := by
  apply usable_methods_exact_of_step_exists c (some chosen) ceiling now
  intro m hm
  obtain ⟨av, hav⟩ := ClientComplete.availability_total m ceiling
  cases av with
  | Err e => exact ⟨none, Or.inl ⟨e, hav, rfl⟩⟩
  | Ok u =>
    cases u
    cases hdisp : m.disposition with
    | Unimplemented =>
      exact ⟨none, Or.inr ⟨hav, by simp [hdisp]⟩⟩
    | Undeclared =>
      exact ⟨none, Or.inr ⟨hav, by simp [hdisp]⟩⟩
    | HandlerPolicy p =>
      exact ⟨some { rpc := m.rpc, regions := alloc.vec.Vec.new domain.Region },
        Or.inr ⟨hav, by simp [hdisp]⟩⟩
    | Requirements =>
      obtain ⟨b, hb⟩ := hscopeTotal m hm hdisp
      cases b with
      | true =>
        exact ⟨some { rpc := m.rpc, regions := alloc.vec.Vec.new domain.Region },
          Or.inr ⟨hav, by simp [hdisp, hb]⟩⟩
      | false =>
        exact ⟨none, Or.inr ⟨hav, by simp [hdisp, hb]⟩⟩


-- ---------------------------------------------------------------------------
-- 5. Client representation invariant preservation.

def ClientInvariant (c : client.Client) : Prop :=
  c.generation.val.length ≤ 16 ∧ c.history.val.length ≤ 4096

theorem generation_bytes_len_le16
    (hgenlen : ∀ v : Std.U64, ∀ g : alloc.vec.Vec Std.U8,
      client.generation_bytes v = .ok g → g.val.length ≤ 16)
    (value : Std.U64) (g : alloc.vec.Vec Std.U8)
    (h : client.generation_bytes value = .ok g) : g.val.length ≤ 16 :=
  hgenlen value g h

theorem new_invariant (catalog : descriptor.Catalog) (session : name.Text)
    (retention : client.Retention) :
    ∃ c, client.Client.new catalog session retention = .ok c ∧ ClientInvariant c := by
  refine ⟨_, ClientComplete.new_exact catalog session retention, ?_⟩
  simp [ClientInvariant]

theorem note_authoritative_denial_preserves (c : client.Client)
    (scope : Option name.Name) (hinv : ClientInvariant c) :
    ∃ c', client.Client.note_authoritative_denial c scope = .ok c' ∧
      ClientInvariant c' := by
  refine ⟨_, ClientComplete.note_authoritative_denial_exact c scope, ?_⟩
  rcases hinv with ⟨hg, _⟩
  exact ⟨hg, by simp⟩

theorem refresh_catalog_preserves (c : client.Client) (catalog : descriptor.Catalog)
    (etag : name.Text) (hinv : ClientInvariant c) :
    ∃ c', client.Client.refresh_catalog c catalog etag = .ok c' ∧
      ClientInvariant c' := by
  cases h : c.loaded_etag with
  | none =>
    refine ⟨_, ClientComplete.refresh_catalog_exact_none c catalog etag h, ?_⟩
    simpa [ClientInvariant] using hinv
  | some old =>
    by_cases heq : old = etag
    · refine ⟨_, ClientComplete.refresh_catalog_exact_same c catalog old etag h heq, ?_⟩
      simpa [ClientInvariant] using hinv
    · refine ⟨_, ClientComplete.refresh_catalog_exact_changed c catalog old etag h heq, ?_⟩
      rcases hinv with ⟨hg, _⟩
      exact ⟨hg, by simp⟩

theorem etag_refresh_preserves (c : client.Client) (stamp : context.Stamp)
    (refresh : client.RefreshAction) (out : client.Client)
    (h : client.Client.etag_refresh c stamp = .ok (refresh, out))
    (hinv : ClientInvariant c) : ClientInvariant out := by
  rcases hinv with ⟨hg, hh⟩
  unfold client.Client.etag_refresh at h
  cases hl : c.loaded_etag with
  | none =>
    rw [hl] at h
    dsimp only at h
    simp [textClone] at h
    rcases h with ⟨_, ho⟩
    rw [← ho]
    exact ⟨hg, hh⟩
  | some old =>
    rw [hl] at h
    dsimp only at h
    rw [textNe_ok] at h
    cases hdec : decide (old ≠ stamp.descriptor_etag) <;> simp [hdec] at h
    all_goals
      have hout : out = c := h.2.symm
      rw [hout]
      exact ⟨hg, hh⟩

theorem sign_in_preserves
    (hgenlen : ∀ v : Std.U64, ∀ g : alloc.vec.Vec Std.U8,
      client.generation_bytes v = .ok g → g.val.length ≤ 16)
    (c : client.Client) (session : name.Text) (hinv : ClientInvariant c) :
    ∃ c', client.Client.sign_in c session = .ok c' ∧ ClientInvariant c' := by
  obtain ⟨o, ho⟩ := ClientComplete.generation_value_total c.generation
  cases o with
  | none =>
    obtain ⟨gen, hbytes⟩ := ClientComplete.generation_bytes_total (⟨1, by decide⟩ : Std.U64)
    refine ⟨_, ClientComplete.sign_in_none_exact c session gen ho hbytes, ?_⟩
    exact ⟨hgenlen _ _ hbytes, by simp⟩
  | some value =>
    by_cases hlt : value.val < 9007199254740991
    · have room : value.val + 1 < UScalarTy.U64.size := by
        have := value.bound
        have h64 : UScalarTy.U64.size = 18446744073709551616 := rfl
        omega
      let inc : Std.U64 := ⟨value.val + 1, room⟩
      have hinc : value + (⟨1, by decide⟩ : Std.U64) = Result.ok inc := by
        simpa [inc] using UScalar.add_of_lt value (⟨1, by decide⟩ : Std.U64) room
      obtain ⟨gen, hbytes⟩ := ClientComplete.generation_bytes_total inc
      refine ⟨_, ClientComplete.sign_in_advance_exact c session value inc gen ho hlt hinc hbytes, ?_⟩
      exact ⟨hgenlen _ _ hbytes, by simp⟩
    · refine ⟨_, ClientComplete.sign_in_exhausted_exact c session value ho (by omega), ?_⟩
      exact ⟨hinv.1, by simp⟩

theorem advance_generation_preserves
    (hgenlen : ∀ v : Std.U64, ∀ g : alloc.vec.Vec Std.U8,
      client.generation_bytes v = .ok g → g.val.length ≤ 16)
    (c c' : client.Client) (r : core.result.Result Unit client.ClientError)
    (h : client.Client.advance_generation c = .ok (r, c'))
    (hinv : ClientInvariant c) : ClientInvariant c' := by
  obtain ⟨o, ho⟩ := ClientComplete.generation_value_total c.generation
  cases o with
  | none =>
    have ha := ClientComplete.advance_generation_none c ho
    rw [h] at ha
    injection ha with hp
    cases hp
    exact hinv
  | some value =>
    by_cases hge : 9007199254740991 ≤ value.val
    · have ha := ClientComplete.advance_generation_exhausted c value ho hge
      rw [h] at ha
      injection ha with hp
      cases hp
      exact hinv
    · have hlt : value.val < 9007199254740991 := by omega
      have room : value.val + 1 < UScalarTy.U64.size := by
        have := value.bound
        have h64 : UScalarTy.U64.size = 18446744073709551616 := rfl
        omega
      let inc : Std.U64 := ⟨value.val + 1, room⟩
      have hinc : value + (⟨1, by decide⟩ : Std.U64) = Result.ok inc := by
        simpa [inc] using UScalar.add_of_lt value (⟨1, by decide⟩ : Std.U64) room
      obtain ⟨gen, hbytes⟩ := ClientComplete.generation_bytes_total inc
      have ha := ClientComplete.advance_generation_success c value inc gen ho hlt hinc hbytes
      rw [h] at ha
      injection ha with hp
      injection hp with _ hc
      cases hc
      exact ⟨hgenlen _ _ hbytes, hinv.2⟩

theorem dispatch_preserves
    (hgenlen : ∀ v : Std.U64, ∀ g : alloc.vec.Vec Std.U8,
      client.generation_bytes v = .ok g → g.val.length ≤ 16)
    (c : client.Client) (anchors : alloc.vec.Vec name.Name)
    (maximum : context.Profile) (hinv : ClientInvariant c) :
    ∃ pair, client.Client.dispatch c anchors maximum = .ok pair ∧
      ClientInvariant pair.2 := by
  cases hservice : c.catalog.service with
  | none =>
    refine ⟨_, ClientComplete.dispatch_no_service_exact c anchors maximum hservice, hinv⟩
  | some service =>
    cases hempty : anchors.val with
    | nil =>
      refine ⟨_, ClientComplete.dispatch_empty_exact c anchors maximum service hservice hempty, hinv⟩
    | cons h t =>
      have hnonempty : anchors.val ≠ [] := by simp [hempty]
      by_cases big : 1024 < anchors.val.length
      · refine ⟨_, ClientComplete.dispatch_too_many_exact c anchors maximum service
          hservice hnonempty big, hinv⟩
      · have hmax : anchors.val.length ≤ 1024 := by omega
        obtain ⟨vr, hvr⟩ := ClientComplete.validate_anchors_total' c anchors
        cases vr with
        | Err e =>
          refine ⟨_, ClientComplete.dispatch_validate_error_exact c anchors maximum service e
            hservice hnonempty hmax hvr, hinv⟩
        | Ok u =>
          cases u
          obtain ⟨pair, hpair⟩ := ClientComplete.advance_generation_total c
          obtain ⟨r, c1⟩ := pair
          cases r with
          | Err e =>
            have hinv1 := advance_generation_preserves hgenlen c c1 (.Err e) hpair hinv
            refine ⟨_, ClientComplete.dispatch_advance_error_exact' c c1 anchors maximum service e
              hservice hnonempty hmax hvr hpair, hinv1⟩
          | Ok u2 =>
            cases u2
            have hinv1 := advance_generation_preserves hgenlen c c1 (.Ok ()) hpair hinv
            refine ⟨_, ClientComplete.dispatch_success_exact c c1 anchors maximum service
              hservice hnonempty hmax hvr hpair, ?_⟩
            exact hinv1


-- Invariant preservation on the exact receive branches proved above.

theorem receive_single_complete_preserves (self : client.Client)
    (frame : client.Frame) (stamp : context.Stamp) (profile : context.Profile)
    (sent : Std.Usize) (p : context.Projected)
    (_hsentEq : frame.sent = (⟨1, by decide⟩ : Std.Usize))
    (_hlenEq : alloc.vec.Vec.len frame.contexts = (⟨1, by decide⟩ : Std.Usize))
    (_hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice context.Projected)
      frame.contexts (⟨0, by decide⟩ : Std.Usize) = .ok p)
    (_hroot : name.Name.is_root p.anchor = .ok true)
    (_hprof : profile = .GrantShaped)
    (_homit : Bool.not p.omitted = true)
    (hist : alloc.vec.Vec client.Frame)
    (_hpush : alloc.vec.Vec.push (alloc.vec.Vec.new client.Frame) frame = .ok hist)
    (hhist : hist.val.length ≤ 4096)
    (discarded : Std.Usize)
    (_hdisc : client.sat_sub sent (alloc.vec.Vec.len frame.contexts) = .ok discarded)
    (refresh : client.RefreshAction) (self' : client.Client)
    (hrefresh : client.Client.etag_refresh
      { self with subject := some stamp.subject, floor := some stamp.token, history := hist }
      stamp = .ok (refresh, self'))
    (hinv : ClientInvariant self) : ClientInvariant self' := by
  have hbase : ClientInvariant
      { self with subject := some stamp.subject, floor := some stamp.token, history := hist } := by
    exact ⟨hinv.1, hhist⟩
  exact etag_refresh_preserves _ stamp refresh self' hrefresh hbase

theorem receive_multi_subject_change_preserves (self : client.Client)
    (frame : client.Frame) (stamp : context.Stamp) (sent : Std.Usize)
    (value inc : Std.U64) (gen' : alloc.vec.Vec Std.U8)
    (_hgenval : client.generation_value self.generation = .ok (some value))
    (_hlt : value.val < 9007199254740991)
    (_hinc : value + (⟨1, by decide⟩ : Std.U64) = Result.ok inc)
    (_hbytes : client.generation_bytes inc = .ok gen')
    (hgenlen : gen'.val.length ≤ 16)
    (discarded : Std.Usize)
    (_hdisc : client.sat_sub sent (alloc.vec.Vec.len frame.contexts) = .ok discarded)
    (hist : alloc.vec.Vec client.Frame)
    (_hpush : alloc.vec.Vec.push (alloc.vec.Vec.new client.Frame) frame = .ok hist)
    (trimmed : alloc.vec.Vec client.Frame)
    (_htrim : client.trim_history hist = .ok trimmed)
    (htrimlen : trimmed.val.length ≤ 4096)
    (refresh : client.RefreshAction) (self' : client.Client)
    (hrefresh : client.Client.etag_refresh
      { self with generation := gen', subject := some stamp.subject,
                  floor := some stamp.token, history := trimmed } stamp = .ok (refresh, self'))
    (_hinv : ClientInvariant self) : ClientInvariant self' := by
  have hbase : ClientInvariant
      { self with generation := gen', subject := some stamp.subject,
                  floor := some stamp.token, history := trimmed } := by
    exact ⟨hgenlen, htrimlen⟩
  exact etag_refresh_preserves _ stamp refresh self' hrefresh hbase

end AuthzProof.ClientRemaining






