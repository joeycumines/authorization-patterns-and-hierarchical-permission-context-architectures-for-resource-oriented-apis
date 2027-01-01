module
public import AuthzProof.BinderConditions
public import AuthzProof.BinderWriterExact
public import AuthzProof.CatalogMethodInputs
public import AuthzProof.BinderFinalItems
public import AuthzProof.BinderDefects
public import AuthzProof.BinderBatch
public import AuthzProof.BinderChosen
public import AuthzProof.BinderSingle
public import AuthzProof.DecodedSound
public import AuthzProof.Execution
public import AuthzProof.SingleCall

/-! Complete exact specification of `request.bind_message_with_aliases` and
    end-to-end instantiation of `Enforcement.BoundOn` for arbitrary catalog
    methods (with requirements, conditions, per-item bindings, writers,
    batches, hoisted conflicts, chosen IDs, and singular targets).

    Exports `message_exact`, `full_plan_input`, `full_plan_counts`,
    `full_plan_resident_of_counts`, `bind_full_exact`, `bind_full_input`,
    `bind_full_resident`, `full_binding`, and `full_binary_binding`. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical
set_option linter.deprecated.syntax false

namespace AuthzProof.Binder
open Gives RequestPaths BindingReads

/-! ## 1. Capacity and storage-cost helpers -/

abbrev MessageCap : Nat := 268435456

private theorem messageCap_room : MessageCap + 2 < UScalarTy.Usize.size := by decide

private theorem bool_gives {f : Result Bool} {P : Prop} {b : Bool}
    (run : f = .ok b) (meaning : b = true ↔ P) :
    Gives Eq f (fun b' => b' = true ↔ P) :=
  of_total ⟨b, run, meaning⟩ fun _ _ hx hy => Bool.eq_iff_iff.mpr (hx.trans hy.symm)

private theorem method_live {c : descriptor.Catalog} (live : Resident c)
    {d : descriptor.Method} (mem : d ∈ c.methods.val) :
    Etag.StorageCost.method d ≤ Storage.userEnd := by
  have upper : Etag.StorageCost.items Etag.StorageCost.method c.methods.val ≤ Storage.userEnd :=
    Nat.le_trans (Nat.le_add_left ..) live
  exact Nat.le_trans (Etag.item_le mem Etag.StorageCost.method) upper

private theorem bindCost_path_le {b : descriptor.Binding} {p : Str} (hp : PathOf b p) :
    p.bytes.val.length ≤ Etag.StorageCost.bindCost b := by
  unfold Etag.StorageCost.bindCost
  rcases hp with h | h | h <;> rw [h] <;> simp [Etag.StorageCost.target, Etag.StorageCost.text] <;> omega

private theorem bindCost_wild_le (b : descriptor.Binding) :
    b.wildcard_variables.val.length ≤ Etag.StorageCost.bindCost b := by
  unfold Etag.StorageCost.bindCost Etag.StorageCost.items
  omega

private theorem size_le_items_rowCost : ∀ (ms : List GuardsTotal.Members),
    GuardsTotal.size ms ≤ Etag.StorageCost.items Etag.StorageCost.rowCost ms
  | [] => Nat.le_refl 0
  | m :: ms => by
    have ih := size_le_items_rowCost ms
    simp only [GuardsTotal.size, Etag.StorageCost.items, Etag.StorageCost.rowCost,
      List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem req_bindCost_le {d : descriptor.Method} {r : descriptor.Requirement}
    (hr : r ∈ d.requirements.val) :
    Etag.StorageCost.bindCost r.binding ≤ Etag.StorageCost.method d := by
  have h0 : Etag.StorageCost.bindCost r.binding ≤ Etag.StorageCost.req r := by
    unfold Etag.StorageCost.req; omega
  have h1 := Etag.item_le hr Etag.StorageCost.req
  have h2 : Etag.StorageCost.items Etag.StorageCost.req d.requirements.val ≤ Etag.StorageCost.method d := by
    unfold Etag.StorageCost.method; omega
  exact Nat.le_trans h0 (Nat.le_trans h1 h2)

private theorem req_cond_le {d : descriptor.Method} {r : descriptor.Requirement}
    (hr : r ∈ d.requirements.val) {cond : Str} (hc : r.condition = some cond) :
    cond.bytes.val.length ≤ Etag.StorageCost.method d := by
  have h0 : cond.bytes.val.length ≤ Etag.StorageCost.req r := by
    simp only [Etag.StorageCost.req, hc, Etag.StorageCost.optional, Etag.StorageCost.text]; omega
  have h1 := Etag.item_le hr Etag.StorageCost.req
  have h2 : Etag.StorageCost.items Etag.StorageCost.req d.requirements.val ≤ Etag.StorageCost.method d := by
    unfold Etag.StorageCost.method; omega
  exact Nat.le_trans h0 (Nat.le_trans h1 h2)

private theorem address_bindCost_le {d : descriptor.Method} {a : descriptor.Address}
    (ha : d.address = some a) :
    Etag.StorageCost.bindCost a.binding ≤ Etag.StorageCost.method d := by
  unfold Etag.StorageCost.method
  rw [ha]
  unfold Etag.StorageCost.optional Etag.StorageCost.addr
  dsimp only
  omega

private theorem batch_cost_le {d : descriptor.Method} {cfg : descriptor.Batch}
    (hb : d.batch = some cfg) :
    Etag.StorageCost.batchCost cfg ≤ Etag.StorageCost.method d := by
  unfold Etag.StorageCost.method
  rw [hb]
  unfold Etag.StorageCost.optional
  dsimp only
  omega

private theorem writer_cost_le {d : descriptor.Method} {w : descriptor.Writer}
    (hw : d.writer = some w) :
    Etag.StorageCost.writerCost w ≤ Etag.StorageCost.method d := by
  unfold Etag.StorageCost.method
  rw [hw]
  unfold Etag.StorageCost.optional
  dsimp only
  omega

private theorem itemCount_le_cap {m : request.Message} {path : Str} {count : Std.Usize}
    (sound : Sound m) (h : ItemCount m path count) :
    count.val ≤ MessageCap := by
  obtain ⟨slot, ⟨labels, _, hcont⟩, eq⟩ := h
  cases slot with
  | none =>
    simp only [Option.elim_none] at eq
    rw [eq]; exact Nat.zero_le _
  | some f =>
    simp only [Option.elim_some] at eq
    obtain ⟨r, hr, rec, atRec, hf⟩ := hcont.under (Under.root m) f rfl
    have hheld := sound.held hr atRec hf
    rw [eq]; exact hheld.few

private theorem positionsFor_le_cap {m : request.Message} {d : descriptor.Method}
    {container : Str} {count : Std.Usize}
    (sound : Sound m) (h : PositionsFor m d container count) :
    count.val ≤ MessageCap := by
  unfold PositionsFor at h
  split at h
  · obtain ⟨real, hreal, eq⟩ := h
    have hr := itemCount_le_cap sound hreal
    rw [eq]
    have h1 : 1 ≤ MessageCap := by decide
    omega
  · exact itemCount_le_cap sound h

private theorem checkCount_le_mul {xs : List request.Item} {K : Nat}
    (h : ∀ it ∈ xs, it.checks.val.length ≤ K) :
    Enforcement.CheckCount xs ≤ xs.length * K := by
  induction xs with
  | nil => simp [Enforcement.CheckCount]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [Enforcement.CheckCount, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at ht ⊢
    omega

private theorem checkCount_replicate_empty (n : Nat) :
    Enforcement.CheckCount (List.replicate n EmptyItem) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, Enforcement.CheckCount, EmptyItem]

private theorem mem_of_mem_dropLast {α : Type} : ∀ {xs : List α} {x : α}, x ∈ xs.dropLast → x ∈ xs
  | [], _, h => by cases h
  | [_], _, h => by cases h
  | a :: b :: rest, x, h => by
    simp only [List.dropLast_cons_cons, List.mem_cons] at h
    rcases h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (mem_of_mem_dropLast h')

private theorem checkCount_dropLast_le : ∀ (xs : List request.Item),
    Enforcement.CheckCount xs.dropLast ≤ Enforcement.CheckCount xs
  | [] => Nat.le_refl _
  | [_] => by simp [Enforcement.CheckCount]
  | a :: b :: rest => by
    have ih := checkCount_dropLast_le (b :: rest)
    simp only [List.dropLast_cons_cons, Enforcement.CheckCount, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-! ## 2. Empty batch, reserve items, pop batch, singular target -/

def IsEmptyBatch (m : request.Message) (d : descriptor.Method) : Prop :=
  ∃ cfg, d.batch = some cfg ∧ ItemCount m cfg.items ⟨0, by decide⟩

theorem empty_batch_exact (m : request.Message) (d : descriptor.Method) (tree : RequestPaths.Tree m)
    (batchOk : ∀ cfg, d.batch = some cfg →
      Utf8Valid cfg.items.bytes.val ∧ cfg.items.bytes.val.length + 2 < UScalarTy.Usize.size) :
    Gives Eq (request.is_empty_batch m d) (fun b => b = true ↔ IsEmptyBatch m d) := by
  unfold request.is_empty_batch IsEmptyBatch
  cases hb : d.batch with
  | none => exact bool_gives rfl (by simp)
  | some cfg =>
    obtain ⟨cv, cr⟩ := batchOk cfg hb
    obtain ⟨count, _, hrun, rfl, hlaw⟩ := item_count m tree cfg.items cv cr
    have hc := (hlaw count).mpr rfl
    simp only [Option.some.injEq, exists_eq_left', hrun, bind_ok]
    refine bool_gives rfl ?_
    simp only [decide_eq_true_eq]
    constructor
    · rintro rfl; exact hc
    · intro h0; exact Gives.unique (item_count m tree cfg.items cv cr) hc h0

theorem reserve_items_preserves {m d before after} {K : Nat}
    (sound : Sound m) (h : BatchReserved m d before after)
    (hlen : before.length ≤ MessageCap)
    (hchecks : ∀ it ∈ before, ∀ c ∈ it.checks.val, Enforcement.CheckInput c)
    (hK : ∀ it ∈ before, it.checks.val.length ≤ K)
    (hun : ∀ it ∈ before, it.address = none)
    (hid : ∀ it ∈ before, it.chosen_id.bytes.val = []) :
    after.val.length ≤ MessageCap ∧
    Enforcement.CheckCount after.val = Enforcement.CheckCount before ∧
    (∀ it ∈ after.val, ∀ c ∈ it.checks.val, Enforcement.CheckInput c) ∧
    (∀ it ∈ after.val, it.checks.val.length ≤ K) ∧
    (∀ it ∈ after.val, it.address = none) ∧
    (∀ it ∈ after.val, it.chosen_id.bytes.val = []) := by
  unfold BatchReserved at h
  cases hd : d.batch with
  | none =>
    rw [hd] at h
    rw [h]
    exact ⟨hlen, rfl, hchecks, hK, hun, hid⟩
  | some cfg =>
    rw [hd] at h
    obtain ⟨count, ⟨real, hreal, hmax⟩, eq⟩ := h
    have hr := itemCount_le_cap sound hreal
    have h1 : 1 ≤ MessageCap := by decide
    have hcount : count.val ≤ MessageCap := by omega
    have hmem : ∀ it ∈ after.val, it ∈ before ∨ it = EmptyItem := by
      intro it hit
      rw [eq] at hit
      rcases List.mem_append.mp hit with h1 | h2
      · exact .inl h1
      · exact .inr (List.eq_of_mem_replicate h2)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eq, List.length_append, List.length_replicate]; omega
    · rw [eq]
      simp only [Enforcement.CheckCount, List.map_append, List.sum_append]
      rw [show ((List.replicate (count.val - before.length) EmptyItem).map
          (fun it => it.checks.val.length)).sum = 0 from checkCount_replicate_empty _]
      omega
    · intro it hit c hc
      rcases hmem it hit with hm | rfl
      · exact hchecks it hm c hc
      · simp [EmptyItem] at hc
    · intro it hit
      rcases hmem it hit with hm | rfl
      · exact hK it hm
      · simp [EmptyItem]
    · intro it hit
      rcases hmem it hit with hm | rfl
      · exact hun it hm
      · rfl
    · intro it hit
      rcases hmem it hit with hm | rfl
      · exact hid it hm
      · rfl

theorem pop_batch_preserves {isEmpty : Bool} {items : alloc.vec.Vec request.Item}
    {after : alloc.vec.Vec request.Item} {blank : Option request.Item} {K : Nat}
    (h : if isEmpty then blank = items.val.getLast? ∧ after.val = items.val.dropLast
        else after = items ∧ blank = none)
    (hlen : items.val.length ≤ MessageCap)
    (hchecks : ∀ it ∈ items.val, ∀ c ∈ it.checks.val, Enforcement.CheckInput c)
    (hK : ∀ it ∈ items.val, it.checks.val.length ≤ K)
    (hcanon : ∀ it ∈ items.val, ∀ n, it.address = some (.Concrete n) → Canonical n)
    (hchosen : ∀ it ∈ items.val, it.chosen_id.bytes.val = []) :
    after.val.length ≤ MessageCap ∧
    Enforcement.CheckCount after.val ≤ Enforcement.CheckCount items.val ∧
    (∀ it ∈ after.val, ∀ c ∈ it.checks.val, Enforcement.CheckInput c) ∧
    (∀ it ∈ after.val, it.checks.val.length ≤ K) ∧
    (∀ it ∈ after.val, ∀ n, it.address = some (.Concrete n) → Canonical n) ∧
    (∀ it ∈ after.val, it.chosen_id.bytes.val = []) ∧
    (∀ it, blank = some it → ∀ c ∈ it.checks.val, Enforcement.CheckInput c) := by
  cases isEmpty with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hlen, Nat.le_refl _, hchecks, hK, hcanon, hchosen, fun _ e => by cases e⟩
  | true =>
    simp only [ite_true] at h
    rcases h with ⟨hblank, hdrop⟩
    have hsub : ∀ it ∈ after.val, it ∈ items.val := fun it hit => by
      rw [hdrop] at hit
      exact mem_of_mem_dropLast hit
    refine ⟨?_, ?_, fun it hit => hchecks it (hsub it hit), fun it hit => hK it (hsub it hit),
      fun it hit => hcanon it (hsub it hit), fun it hit => hchosen it (hsub it hit), ?_⟩
    · rw [hdrop, List.length_dropLast]; omega
    · rw [hdrop]; exact checkCount_dropLast_le items.val
    · intro it heq
      rw [hblank] at heq
      exact hchecks it (List.mem_of_getLast? heq)

/-- What the call names, and whether the caller may not see what that name led to. -/
def SingularTargetOf (m : request.Message) (d : descriptor.Method)
    (aliases : alias.Aliases) (out : Option request.Address × Bool) : Prop :=
  match d.address, d.requirements.val.head? with
  | some a, some r =>
    if a.binding.per_item then out = (none, false)
    else ∃ c, DirectCheck AddressRead m a.binding r.permission aliases c ∧ out = (some c.address, c.hidden.isSome)
  | _, _ => out = (none, false)

theorem singular_target_exact (m : request.Message) (d : descriptor.Method)
    (aliases : alias.Aliases) (sound : Readable m)
    (targets : PlanNames.Targets aliases)
    (addrOk : ∀ a, d.address = some a →
      (∀ p, PathOf a.binding p →
        Utf8Valid p.bytes.val ∧ p.bytes.val.length + 1 < UScalarTy.Usize.size) ∧
      a.binding.wildcard_variables.val.length + 256 < UScalarTy.Usize.size) :
    Gives Eq (request.singular_target m d aliases)
      (SingularTargetOf m d aliases) := by
  unfold request.singular_target SingularTargetOf
  cases haddr : d.address with
  | none => exact ret rfl
  | some a =>
    cases hper : a.binding.per_item with
    | true =>
      cases hreqs : d.requirements.val with
      | nil => dsimp only [List.head?_nil]; simp only [hper, ite_true]; exact ret rfl
      | cons r rs => dsimp only [List.head?_cons]; simp only [hper, ite_true]; exact ret rfl
    | false =>
      have hemp := Enforcement.empty d.requirements
      cases hreqs : d.requirements.val with
      | nil =>
        simp only [hreqs, decide_true] at hemp
        simp only [hper, Bool.false_eq_true, ite_false, hemp, bind_ok, ite_true]
        exact ret rfl
      | cons r rs =>
        simp only [hreqs, List.cons_ne_nil, decide_false] at hemp
        have at0 : d.requirements.val[(⟨0, by decide⟩ : Std.Usize).val]? = some r := by rw [hreqs]; rfl
        obtain ⟨hpath, hwild⟩ := addrOk a haddr
        simp only [hper, Bool.false_eq_true, ite_false, hemp, bind_ok,
          SchemaRules.index_known at0, List.head?_cons]
        exact SchemaRules.bind_fact
          (direct m sound a.binding r.permission aliases hpath targets hwild)
          (fun _ _ => ret rfl)

theorem singular_target_input {c : descriptor.Catalog} (live : Resident c)
    {d : descriptor.Method} (mem : d ∈ c.methods.val)
    {m : request.Message} (sound : Readable m) {aliases out n}
    (h : SingularTargetOf m d aliases out)
    (saved : out.1 = some (.Concrete n)) : Canonical n := by
  unfold SingularTargetOf at h
  cases haddr : d.address with
  | none => rw [haddr] at h; simp [h] at saved
  | some a =>
    cases hhead : d.requirements.val.head? with
    | none => rw [haddr, hhead] at h; simp [h] at saved
    | some r =>
      rw [haddr, hhead] at h
      cases hper : a.binding.per_item with
      | true => simp only [hper, ite_true] at h; simp [h] at saved
      | false =>
        simp only [hper, Bool.false_eq_true, ite_false] at h
        obtain ⟨chk, hdir, eq⟩ := h
        have hcin := direct_check_input sound hdir
          (requirement_key_live live mem (List.mem_of_head? hhead)) (fun _ _ => address_real)
        exact hcin.name n (Option.some.inj ((congrArg Prod.fst eq).symm.trans saved))

/-! ## 3. Loop 0 (requirements collection) and `BeforeWriter` -/

def ReqLoopOf (m : request.Message) (d : descriptor.Method) (aliases : alias.Aliases) :
    ChecksAndItems → Prop :=
  Collected (fun r before after => CollectRequirementOf m d r aliases before after)
    d.requirements.val InitialChecks

private theorem req_loop_exact
    {c : descriptor.Catalog} (facts : SchemaRules.CatalogFacts c) (live : Resident c)
    {d : descriptor.Method} (mem : d ∈ c.methods.val)
    (m : request.Message) (sound : Sound m)
    (aliases : alias.Aliases) (targets : PlanNames.Targets aliases)
    (paths : MethodPaths d) :
    Gives Eq (request.bind_message_with_aliases_loop0 d m aliases
        (alloc.vec.Vec.new request.Check) (alloc.vec.Vec.new request.Item) ⟨0, by decide⟩)
      (fun out => ∃ done, ReqLoopOf m d aliases done ∧ out = CollectedAs d done) := by
  have read := sound_readable sound
  have hsmall := facts.methods d mem
  have hd_live := method_live live mem
  let inv : Nat → ChecksAndItems → Prop := fun k s =>
    s.1.val.length ≤ k ∧
    s.2.val.length ≤ MessageCap ∧
    (∀ it ∈ s.2.val, it.checks.val.length ≤ 2 * k) ∧
    (∀ c ∈ s.1.val, Enforcement.CheckInput c) ∧
    (∀ it ∈ s.2.val, ItemFresh it)
  have hpos : ∀ (r : descriptor.Requirement) container count,
      SchemaRules.ContainerName r.binding container →
      PositionsFor m d container count → count.val ≤ MessageCap :=
    fun _ _ _ _ hp => positionsFor_le_cap sound hp
  refine collect_requirements d m aliases InitialChecks
    (fun r before after => CollectRequirementOf m d r aliases before after)
    inv
    ⟨Nat.le_refl 0, Nat.zero_le _, by simp [InitialChecks], by simp [InitialChecks], by simp [InitialChecks]⟩
    ?_
  intro k r atR s hs
  have hr : r ∈ d.requirements.val := List.mem_of_getElem? atR
  have kt : k < d.requirements.val.length := (List.getElem?_eq_some_iff.mp atR).1
  have hkey : r.permission.key.bytes.val.length ≤ Storage.userEnd := requirement_key_live live mem hr
  have hbc : Etag.StorageCost.bindCost r.binding ≤ Storage.userEnd :=
    Nat.le_trans (req_bindCost_le hr) hd_live
  have ⟨hpathV, hcondV⟩ := paths.requirements r hr
  have pathOk : ∀ p, PathOf r.binding p →
      Utf8Valid p.bytes.val ∧
      p.bytes.val.length + p.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      p.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax := by
    intro p hp
    have pl := Nat.le_trans (bindCost_path_le hp) hbc
    have h1 : Storage.userEnd + Storage.userEnd + 2 < UScalarTy.Usize.size := by decide
    have h2 : Storage.userEnd ≤ Aeneas.Bounded.Capacity.isizeMax := by decide
    exact ⟨hpathV p hp, by omega, by omega⟩
  have condOk : ∀ cond, r.condition = some cond →
      Utf8Valid cond.bytes.val ∧
      cond.bytes.val.length + cond.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      cond.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax := by
    intro cond hc
    have cl := Nat.le_trans (req_cond_le hr hc) hd_live
    have h1 : Storage.userEnd + Storage.userEnd + 2 < UScalarTy.Usize.size := by decide
    have h2 : Storage.userEnd ≤ Aeneas.Bounded.Capacity.isizeMax := by decide
    exact ⟨hcondV cond hc, by omega, by omega⟩
  have wildRoom : r.binding.wildcard_variables.val.length + 256 < UScalarTy.Usize.size := by
    have wl := Nat.le_trans (bindCost_wild_le r.binding) hbc
    have h1 : Storage.userEnd + 256 < UScalarTy.Usize.size := by decide
    omega
  have hreq_lim := hsmall.1
  have opRoom : s.1.val.length + 1 < UScalarTy.Usize.size := by
    have : 16777216 + 1 < UScalarTy.Usize.size := by decide
    have := hs.1
    omega
  have checksRoom : ∀ (j : Nat) (it : request.Item), s.2.val[j]? = some it →
      it.checks.val.length + 2 < UScalarTy.Usize.size := by
    intro j it hit
    have := hs.2.2.1 it (List.mem_of_getElem? hit)
    have : 2 * 16777216 + 2 < UScalarTy.Usize.size := by decide
    omega
  refine ⟨collect_requirement_exact m d r s aliases MessageCap read opRoom
      (by decide) hs.2.1 (hpos r) checksRoom pathOk condOk targets wildRoom hkey, ?_⟩
  intro out hout
  have hp := collectRequirementOf_preserves hkey read hout hs.2.1 (hpos r) hs.2.2.2.2 hs.2.2.2.1
  refine ⟨by have := hs.1; have := hp.1; omega, hp.2.2.1, ?_, hp.2.1, hp.2.2.2.1⟩
  intro it hit
  obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hit
  have hgrow := hp.2.2.2.2 idx it hidx
  cases hprev : s.2.val[idx]? with
  | none =>
    simp only [hprev, Option.elim_none] at hgrow
    omega
  | some old =>
    simp only [hprev, Option.elim_some] at hgrow
    have := hs.2.2.1 old (List.mem_of_getElem? hprev)
    omega

theorem before_writer_of_req_loop {c : descriptor.Catalog} (live : Resident c)
    {d : descriptor.Method} (mem : d ∈ c.methods.val)
    {m : request.Message} (sound : Sound m) {aliases state}
    (h : ReqLoopOf m d aliases state) :
    BeforeWriter d MessageCap state := by
  have read := sound_readable sound
  suffices aux : ∀ rs s out,
      Collected (fun r before after => CollectRequirementOf m d r aliases before after) rs s out →
      (∀ r ∈ rs, r ∈ d.requirements.val) →
      s.1.val.length + rs.length ≤ d.requirements.val.length →
      s.2.val.length ≤ MessageCap →
      (∀ it ∈ s.2.val, it.checks.val.length + 2 * rs.length ≤ 2 * d.requirements.val.length) →
      (∀ x ∈ s.1.val, Enforcement.CheckInput x) →
      (∀ it ∈ s.2.val, ItemFresh it) →
      BeforeWriter d MessageCap out by
    exact aux _ _ _ h (fun _ hr => hr) (by simp [InitialChecks])
      (by simp [InitialChecks]) (by simp [InitialChecks]) (by simp [InitialChecks]) (by simp [InitialChecks])
  intro rs s out trace
  induction trace with
  | ready =>
    intro _ hop hcap hchk hopin hfresh
    exact ⟨⟨hcap, by simpa using hop, fun it hit => by simpa using hchk it hit,
      hopin, fun it hit => (hfresh it hit).checks,
      fun it hit => (hfresh it hit).address,
      fun it hit => (hfresh it hit).chosen⟩,
      fun it hit => (hfresh it hit).valid⟩
  | @check req st mid tail out step _ ih =>
    intro hmem hop hcap hchk hopin hfresh
    have hkey := requirement_key_live live mem (hmem req List.mem_cons_self)
    have hpos : ∀ container count, SchemaRules.ContainerName req.binding container →
        PositionsFor m d container count → count.val ≤ MessageCap :=
      fun _ _ _ hp => positionsFor_le_cap sound hp
    have hp := collectRequirementOf_preserves hkey read step hcap hpos hfresh hopin
    refine ih (fun r hr => hmem r (List.mem_cons_of_mem _ hr))
      (by simp only [List.length_cons] at hop; have := hp.1; omega)
      hp.2.2.1 ?_ hp.2.1 hp.2.2.2.1
    intro it hit
    obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hit
    have hgrow := hp.2.2.2.2 idx it hidx
    simp only [List.length_cons] at hchk hop
    cases hprev : st.2.val[idx]? with
    | none =>
      rw [hprev] at hgrow
      dsimp only [Option.elim_none] at hgrow
      omega
    | some old =>
      rw [hprev] at hgrow
      dsimp only [Option.elim_some] at hgrow
      have := hchk old (List.mem_of_getElem? hprev)
      omega

/-! ## 4. Writer room & readiness -/

theorem writer_room_of_small {d : descriptor.Method} (small : SchemaRules.SmallMethod d) :
    WriterRoom d MessageCap where
  slots := messageCap_room
  checks := by
    have hreq := small.1
    have hvg : WriterGuards d ≤ 16777216 := by
      unfold WriterGuards
      cases hw : d.writer with
      | none => exact Nat.zero_le _
      | some w => exact (small.2.2.1 w hw).2.1
    have : 2 * 16777216 + 4 * 16777216 + 2 < UScalarTy.Usize.size := by decide
    omega

theorem writer_ready_of_catalog
    {c : descriptor.Catalog} (facts : SchemaRules.CatalogFacts c) (live : Resident c)
    {d : descriptor.Method} (mem : d ∈ c.methods.val)
    {m : request.Message} (sound : Sound m)
    {aliases : alias.Aliases} (targets : PlanNames.Targets aliases)
    (paths : MethodPaths d) (named : MethodNamed d) :
    WriterReady m d aliases MessageCap where
  sound := sound
  targets := targets
  batchItems := by
    intro cfg hb
    have hlen := Nat.le_trans (by
      unfold Etag.StorageCost.batchCost Etag.StorageCost.text; omega :
      cfg.items.bytes.val.length ≤ Etag.StorageCost.batchCost cfg)
      (Nat.le_trans (batch_cost_le hb) (method_live live mem))
    have : Storage.userEnd + 2 < UScalarTy.Usize.size := by decide
    exact ⟨(paths.batch cfg hb).1, by omega⟩
  batchCap := fun _ => by decide
  primaryKey := fun _ => Enforcement.primary_live live mem
  writer := by
    intro w hw
    have hwc : Etag.StorageCost.writerCost w ≤ Storage.userEnd :=
      Nat.le_trans (writer_cost_le hw) (method_live live mem)
    have hwc_unfold : w.body.bytes.val.length + Etag.StorageCost.bindCost w.binding +
        Etag.StorageCost.items Etag.StorageCost.rowCost w.shape.messages.val ≤ Storage.userEnd := by
      simpa only [Etag.StorageCost.writerCost, Etag.StorageCost.text] using hwc
    have hclosed := (facts.methods d mem).2.2.1 w hw |>.2.2
    have hgrounded : GuardsTotal.Grounded w.shape.messages.val := {
      child := fun ms hms f hf c hc => hclosed ms hms f hf c hc
      few := by
        have h1 := size_le_items_rowCost w.shape.messages.val
        have : Storage.userEnd + 1 < UScalarTy.Usize.size := by decide
        omega
      short := by
        have h1 : w.shape.messages.val.length ≤ Etag.StorageCost.items Etag.StorageCost.rowCost w.shape.messages.val := by
          unfold Etag.StorageCost.items; omega
        have : Storage.userEnd + 1 < UScalarTy.Usize.size := by decide
        omega
    }
    have ⟨hbodyV, hpathV⟩ := paths.writer w hw
    have hUsize1 : Storage.userEnd + Storage.userEnd + 12 < UScalarTy.Usize.size := by decide
    have hUsize18 : Storage.userEnd + 18 < UScalarTy.Usize.size := by decide
    have hIsize : Storage.userEnd ≤ Aeneas.Bounded.Capacity.isizeMax := by decide
    refine ⟨hgrounded, named w hw, hbodyV, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · intro p hp
      have hpl := bindCost_path_le hp
      exact ⟨hpathV p hp, by omega, by omega, by omega, by omega⟩
    · have hwl := bindCost_wild_le w.binding
      have : Storage.userEnd + 256 < UScalarTy.Usize.size := by decide
      omega
    · intro ms hms f hf g hg
      have h1 : g.key.bytes.val.length ≤ Etag.StorageCost.field f := by
        simp only [Etag.StorageCost.field, hg, Etag.StorageCost.optional, Etag.StorageCost.perm,
          Etag.StorageCost.text]
        omega
      have h2 : Etag.StorageCost.field f ≤ Etag.StorageCost.rowCost ms :=
        Etag.item_le hf Etag.StorageCost.field
      have h3 : Etag.StorageCost.rowCost ms ≤
          Etag.StorageCost.items Etag.StorageCost.rowCost w.shape.messages.val :=
        Etag.item_le hms Etag.StorageCost.rowCost
      omega
    · intro _ _ _ n hpos
      exact positionsFor_le_cap sound hpos

/-! ## 5. Post-writer `report_update` tail -/

private theorem report_update_tail_exact (d : descriptor.Method) (allow : Bool)
    (checks : alloc.vec.Vec request.Check) :
    Gives Eq (if allow then do
      let standard ← descriptor.Method.is_standard d .Update
      if standard then request.report_update d checks else .ok checks
    else .ok checks)
      (fun out => Pick (allow = true ∧ Standard d .Update) (Reported d checks.val) (· = checks.val) out.val) := by
  cases allow
  · refine (ret rfl).same (fun out => ?_)
    simp [Pick]
    exact ⟨Slice.val_inj, congrArg Slice.val⟩
  · obtain ⟨yes, _, test, rfl, only⟩ := standard d .Update
    have cond := (only yes).mpr rfl
    simp only [ite_true, bind_ok, test, true_and]
    refine pick_iff cond ?_ ?_
    · intro _
      obtain ⟨out, _, run, rfl, law⟩ := report_update d checks
      exact ⟨out, out, run, rfl, fun other =>
        ⟨fun h => Slice.val_inj ((law other.val).mp h), fun h => (law other.val).mpr (congrArg Slice.val h)⟩⟩
    · intro _
      exact (ret rfl).same fun o => ⟨Slice.val_inj, congrArg Slice.val⟩

/-! ## 6. Loop 1 (`bind_message_with_aliases_loop1`) and address-invariance of `ItemDefect` -/

private theorem outside_of_address_eq {d : descriptor.Method} {parent : request.Address}
    {a b : request.Item} (h : a.address = b.address) :
    Outside d parent a ↔ Outside d parent b := by
  simp only [Outside, h]

private theorem duplicate_of_addresses_eq {m : request.Message} {d : descriptor.Method}
    {batch : descriptor.Batch} {xs ys : List request.Item} {isPartial : Bool} {i : Std.Usize}
    (h : Addresses xs = Addresses ys) :
    Duplicate m d batch xs isPartial i ↔ Duplicate m d batch ys isPartial i := by
  have hlen : xs.length = ys.length := by
    have := congrArg List.length h
    simpa [Addresses] using this
  have hboth : ∀ k : Nat, xs[k]?.map (fun it => (it.address, it.hidden)) = ys[k]?.map (fun it => (it.address, it.hidden)) := by
    intro k
    have := congrArg (fun l => l[k]?) h
    simpa only [Addresses, List.getElem?_map] using this
  have haddr : ∀ k : Nat, xs[k]?.map (·.address) = ys[k]?.map (·.address) := fun k => by
    simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map Prod.fst) (hboth k)
  have htold : ∀ j : Std.Usize, Told isPartial xs j ↔ Told isPartial ys j := fun j => by
    have hides : xs[j.val]?.map (·.hidden) = ys[j.val]?.map (·.hidden) := by
      simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map Prod.snd) (hboth j.val)
    unfold Told
    cases hx : xs[j.val]? <;> cases hy : ys[j.val]? <;> simp_all
  have hcoll : ∀ j : Std.Usize, Collision m d batch xs i j ↔ Collision m d batch ys i j := by
    intro j
    constructor
    · rintro ⟨a, b, ha, hb, ⟨x, y, hxa, hyb, hxy⟩, hsh⟩
      have ha' := haddr i.val
      have hb' := haddr j.val
      rw [ha, Option.map_some] at ha'
      rw [hb, Option.map_some] at hb'
      cases hya : ys[i.val]? with
      | none => simp [hya] at ha'
      | some a' =>
        cases hyb' : ys[j.val]? with
        | none => simp [hyb'] at hb'
        | some b' =>
          simp [hya] at ha'
          simp [hyb'] at hb'
          exact ⟨a', b', hya, hyb', ⟨x, y, ha'.symm.trans hxa, hb'.symm.trans hyb, hxy⟩, hsh⟩
    · rintro ⟨a, b, ha, hb, ⟨x, y, hxa, hyb, hxy⟩, hsh⟩
      have ha' := (haddr i.val).symm
      have hb' := (haddr j.val).symm
      rw [ha, Option.map_some] at ha'
      rw [hb, Option.map_some] at hb'
      cases hxa' : xs[i.val]? with
      | none => simp [hxa'] at ha'
      | some a' =>
        cases hxb' : xs[j.val]? with
        | none => simp [hxb'] at hb'
        | some b' =>
          simp [hxa'] at ha'
          simp [hxb'] at hb'
          exact ⟨a', b', hxa', hxb', ⟨x, y, ha'.symm.trans hxa, hb'.symm.trans hyb, hxy⟩, hsh⟩
  simp only [Duplicate, hlen, hcoll, htold]

private theorem itemDefect_of_addresses_eq {hoist : descriptor.Batch → Std.Usize → Prop}
    {m : request.Message} {d : descriptor.Method} {parent : Option request.Check}
    {xs ys : List request.Item} {isPartial : Bool} {i : Std.Usize}
    (h : Addresses xs = Addresses ys) :
    ItemDefect hoist m d parent xs isPartial i ↔ ItemDefect hoist m d parent ys isPartial i := by
  have haddr : ∀ k : Nat, xs[k]?.map (·.address) = ys[k]?.map (·.address) := by
    intro k
    have := congrArg (fun l => l[k]?.map Prod.fst) h
    simpa only [Addresses, List.getElem?_map, Option.map_map, Function.comp_def] using this
  have hout : ∀ p : request.Check,
      (∃ it, xs[i.val]? = some it ∧ Outside d p.address it) ↔
      (∃ it, ys[i.val]? = some it ∧ Outside d p.address it) := by
    intro p
    have hi := haddr i.val
    constructor
    · rintro ⟨it, hit, ho⟩
      rw [hit, Option.map_some] at hi
      cases hy : ys[i.val]? with
      | none => simp [hy] at hi
      | some it' =>
        simp only [hy, Option.map_some, Option.some.injEq] at hi
        exact ⟨it', rfl, (outside_of_address_eq hi).mp ho⟩
    · rintro ⟨it, hit, ho⟩
      have hi' := hi.symm
      rw [hit, Option.map_some] at hi'
      cases hx : xs[i.val]? with
      | none => simp [hx] at hi'
      | some it' =>
        simp only [hx, Option.map_some, Option.some.injEq] at hi'
        exact ⟨it', rfl, (outside_of_address_eq hi').mp ho⟩
  have hdup : ∀ batch, Duplicate m d batch xs isPartial i ↔ Duplicate m d batch ys isPartial i :=
    fun _ => duplicate_of_addresses_eq h
  unfold ItemDefect
  constructor
  · rintro ⟨batch, hb, h1 | ⟨ha, ⟨p, it, hp, hit, ho⟩ | hd⟩⟩
    · exact ⟨batch, hb, .inl h1⟩
    · obtain ⟨it', hit', ho'⟩ := (hout p).mp ⟨it, hit, ho⟩
      exact ⟨batch, hb, .inr ⟨ha, .inl ⟨p, it', hp, hit', ho'⟩⟩⟩
    · exact ⟨batch, hb, .inr ⟨ha, .inr ((hdup batch).mp hd)⟩⟩
  · rintro ⟨batch, hb, h1 | ⟨ha, ⟨p, it, hp, hit, ho⟩ | hd⟩⟩
    · exact ⟨batch, hb, .inl h1⟩
    · obtain ⟨it', hit', ho'⟩ := (hout p).mpr ⟨it, hit, ho⟩
      exact ⟨batch, hb, .inr ⟨ha, .inl ⟨p, it', hp, hit', ho'⟩⟩⟩
    · exact ⟨batch, hb, .inr ⟨ha, .inr ((hdup batch).mpr hd)⟩⟩

private theorem same_slot_local {α : Type} {xs : List α} {i : Nat} {x : α}
    (atI : xs[i]? = some x) : xs.set i x = xs := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp atI
  rw [← eq, List.set_getElem_self]

/-- What the last walk does to an item: it adds the defects found, and nothing else. -/
structure MarkedItem (defect : Std.Usize → Prop) (i : Std.Usize) (old out : request.Item) : Prop where
  same : out = { old with invalid := out.invalid }
  invalid : out.invalid = true ↔ old.invalid = true ∨ defect i

theorem loop1_step_exact (m : request.Message) (d : descriptor.Method)
    (parent : Option request.Check) (isPartial : Bool)
    (before : List request.Item) (xs : ItemVector) (inv : Bool) (index : Std.Usize)
    (lt : index.val < xs.val.length)
    (sameAddr : Addresses xs.val = Addresses before)
    (ids : ∀ b, d.batch = some b → Identified m b xs.val)
    (canon : ∀ it n, xs.val[index.val]? = some it → it.address = some (.Concrete n) → Canonical n)
    (sound : Sound m)
    (batchOk : ∀ cfg, d.batch = some cfg →
      Utf8Valid cfg.items.bytes.val ∧ cfg.items.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      ∀ id, cfg.item_id = some id →
        Utf8Valid id.bytes.val ∧ id.bytes.val.length + 1 < UScalarTy.Usize.size) :
    ∃ (ys : ItemVector) (inv1 : Bool) (next : Std.Usize),
      finalizeBody m d parent isPartial (xs, inv, index) = .ok (.cont (ys, inv1, next)) ∧
      next.val = index.val + 1 ∧
      ys.val.length = xs.val.length ∧
      Addresses ys.val = Addresses xs.val ∧
      (∀ k, k ≠ index.val → ys.val[k]? = xs.val[k]?) ∧
      (∀ old new, xs.val[index.val]? = some old → ys.val[index.val]? = some new →
        MarkedItem (ItemDefect (HoistedConflict m) m d parent before isPartial) index old new) ∧
      (inv1 = true ↔ inv = true ∨ isPartial = false ∧ ∃ it, ys.val[index.val]? = some it ∧ it.invalid = true) := by
  let old := xs.val[index.val]'lt
  have atOld : xs.val[index.val]? = some old := List.getElem?_eq_getElem lt
  have hhoist : ∀ b, d.batch = some b →
      Gives Eq (request.hoisted_conflict m b index) (fun x => x = true ↔ HoistedConflict m b index) := by
    intro b hb
    obtain ⟨bv, br, _⟩ := batchOk b hb
    exact hoisted_conflict_exact m b index sound bv br
  -- Step 2: item_invalid
  have hd_eta : descriptor.Method.mk d.rpc d.input d.disposition d.effect d.requirements d.address
      d.batch d.item_filter d.server_streaming d.writer = d := by cases d; rfl
  obtain ⟨bad, _, hbad_run, rfl, hbad_law⟩ :=
    item_invalid m d parent xs.deref isPartial index lt canon (HoistedConflict m) hhoist
      (fun b hb k => by
        obtain ⟨bv, br, hid⟩ := batchOk b hb
        exact chosen_item m b k (sound_readable sound) ⟨bv, br⟩ hid) ids
  have hbad_iff : bad = true ↔ ItemDefect (HoistedConflict m) m d parent before isPartial index :=
    ((hbad_law bad).mpr rfl).trans (itemDefect_of_addresses_eq sameAddr)
  -- Step 3: write_invalid
  have winv : ∃ items2,
      (if bad then do
        let (i1, index_mut_back) ← alloc.vec.Vec.index_mut
          (core.slice.index.SliceIndexUsizeSlice request.Item) xs index
        .ok (index_mut_back { i1 with invalid := true })
      else .ok xs) = .ok items2 ∧
      items2.val = xs.val.set index.val { old with invalid := old.invalid || bad } := by
    cases bad with
    | false =>
      refine ⟨xs, rfl, ?_⟩
      simp only [Bool.or_false]
      exact (same_slot_local atOld).symm
    | true =>
      obtain ⟨⟨it, put⟩, hmut, hfound, hback⟩ := Triple.total (Triple.vec_index_mut_spec xs index) lt
      have same : it = old := Option.some.inj (hfound.symm.trans atOld)
      subst it
      exact ⟨put { old with invalid := true }, by simp only [ite_true, hmut, bind_ok],
        by simpa only [Bool.or_true] using hback _⟩
  obtain ⟨items2, hwinv_run, hitems2_xs⟩ := winv
  have hlen2 : items2.val.length = xs.val.length := by rw [hitems2_xs, List.length_set]
  have at2 : items2.val[index.val]? = some { old with invalid := old.invalid || bad } := by
    rw [hitems2_xs, List.getElem?_set_self lt]
  have haddr2 : Addresses items2.val = Addresses xs.val := by
    rw [hitems2_xs]; exact addresses_set atOld rfl rfl
  let newInv : Bool := if old.invalid || bad then (if isPartial then inv else true) else inv
  have idx_lt : index < xs.len := by change index.val < xs.len.val; rw [xs.len_val]; exact lt
  have hnext_room : index.val + 1 < UScalarTy.Usize.size := by have := xs.bound; omega
  let next : Std.Usize := ⟨index.val + 1, hnext_room⟩
  have hinc : (index + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok next :=
    UScalar.add_of_lt index ⟨1, by decide⟩ hnext_room
  have hstep : finalizeBody m d parent isPartial (xs, inv, index) = .ok (.cont (items2, newInv, next)) := by
    unfold finalizeBody request.bind_message_with_aliases_loop1.body
    rw [ite_eq_left idx_lt]
    dsimp only
    rw [hd_eta, hbad_run, bind_ok]
    cases bad with
    | false =>
      cases hwinv_run
      simp only [Bool.false_eq_true, ite_false, bind_ok, SchemaRules.index_known at2]
      cases h_iv : old.invalid <;> cases isPartial <;>
        simp only [newInv, h_iv, Bool.or_false, Bool.false_eq_true, ite_false, ite_true, bind_ok, hinc]
    | true =>
      simp only [ite_true] at hwinv_run ⊢
      obtain ⟨⟨i1, back⟩, hmut, hfin_w⟩ := Follow.passed hwinv_run
      cases hfin_w
      simp only [hmut, bind_ok, SchemaRules.index_known at2]
      cases isPartial <;>
        simp only [newInv, Bool.or_true, ite_true, Bool.false_eq_true, ite_false, bind_ok, hinc]
  refine ⟨items2, newInv, next, hstep, rfl, hlen2, haddr2, ?_, ?_, ?_⟩
  · intro k hk; rw [hitems2_xs, List.getElem?_set_ne (Ne.symm hk)]
  · intro o n ho hn
    cases Option.some.inj (ho.symm.trans atOld)
    cases Option.some.inj (hn.symm.trans at2)
    refine ⟨rfl, ?_⟩
    change (old.invalid || bad) = true ↔ _
    rw [Bool.or_eq_true, hbad_iff]
  · simp only [newInv, at2, Option.some.injEq, exists_eq_left']
    cases inv <;> cases isPartial <;> cases (old.invalid || bad) <;> simp

theorem finalize_items_exact (m : request.Message) (d : descriptor.Method)
    (parent : Option request.Check) (isPartial : Bool)
    (items : ItemVector) (initial : Bool)
    (canon : ∀ it ∈ items.val, ∀ n, it.address = some (.Concrete n) → Canonical n)
    (sound : Sound m)
    (batchOk : ∀ cfg, d.batch = some cfg →
      Utf8Valid cfg.items.bytes.val ∧ cfg.items.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      ∀ id, cfg.item_id = some id →
        Utf8Valid id.bytes.val ∧ id.bytes.val.length + 1 < UScalarTy.Usize.size) :
    ∃ chosen, request.complete_items m d items = .ok chosen ∧
    Gives Eq (request.bind_message_with_aliases_loop1 d.rpc d.input d.disposition d.effect
        d.requirements d.address d.batch d.item_filter d.server_streaming d.writer
        m chosen initial parent isPartial ⟨0, by decide⟩)
      (FinalItems m d (ItemDefect (HoistedConflict m) m d parent items.val isPartial) items.val isPartial initial) := by
  obtain ⟨chosen, choosing, picked⟩ := complete_items m d items
    (fun b hb k => by
      obtain ⟨bv, br, hid⟩ := batchOk b hb
      exact chosen_item m b k (sound_readable sound) ⟨bv, br⟩ hid)
    (fun b hb k => deletes_missing m d b k sound (batchOk b hb).1 (batchOk b hb).2.1)
  have addressed := picked.addresses items.bound
  have count := picked.count
  refine ⟨chosen, choosing, ?_⟩
  have walk : ∀ (k : Nat) (cur : ItemVector) (inv : Bool) (idx : Std.Usize)
      (hle : idx.val ≤ items.val.length), items.val.length - idx.val = k →
      cur.val.length = items.val.length →
      Addresses cur.val = Addresses items.val →
      (∀ b, d.batch = some b → Identified m b cur.val) →
      (∀ (j : Nat) old new, (hj : j < idx.val) → chosen.val[j]? = some old → cur.val[j]? = some new →
        MarkedItem (ItemDefect (HoistedConflict m) m d parent items.val isPartial)
          ⟨j, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hj hle) (Nat.le_of_lt items.bound)⟩ old new) →
      (∀ (j : Nat), idx.val ≤ j → cur.val[j]? = chosen.val[j]?) →
      (inv = true ↔ initial = true ∨ isPartial = false ∧
        ∃ (j : Nat) (it : request.Item), j < idx.val ∧ cur.val[j]? = some it ∧ it.invalid = true) →
      ∃ ticks out, ticks ≤ k + 1 ∧
        Runs (finalizeBody m d parent isPartial) (cur, inv, idx) ticks (.ok out) ∧
        FinalItems m d (ItemDefect (HoistedConflict m) m d parent items.val isPartial) items.val isPartial initial out := by
    intro k
    induction k with
    | zero =>
      intro cur inv idx hle hk hlen _ _ hdone _ hinv
      have not_lt : ¬ idx < cur.len := by
        change ¬ idx.val < cur.len.val; rw [cur.len_val]; omega
      have hstop : finalizeBody m d parent isPartial (cur, inv, idx) = .ok (.done (cur, inv)) := by
        unfold finalizeBody request.bind_message_with_aliases_loop1.body
        simp only [ite_eq_right not_lt]
      refine ⟨1, (cur, inv), Nat.le_refl _, .done hstop, hlen, ?_, ?_⟩
      · intro i old new ho hn
        have hi_lt : i.val < items.val.length := (List.getElem?_eq_some_iff.mp ho).1
        have lt' : i.val < chosen.val.length := by omega
        have named := picked.items i old _ ho (List.getElem?_eq_getElem lt')
        have marked := hdone i.val _ new (by omega) (List.getElem?_eq_getElem lt') hn
        have same := marked.same
        exact ⟨by rw [same, named.same], by rw [same, named.same], by rw [same, named.same], by rw [same]; exact named.id,
          by rw [same]; exact named.gone, marked.invalid.trans (by rw [named.same])⟩
      · refine hinv.trans ?_
        constructor
        · rintro (h | ⟨hp, j, it, _, hjt, hit⟩)
          · exact .inl h
          · exact .inr ⟨hp, it, List.mem_of_getElem? hjt, hit⟩
        · rintro (h | ⟨hp, it, hit, hbad⟩)
          · exact .inl h
          · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hit
            dsimp only at hj
            exact .inr ⟨hp, j, it, by have := (List.getElem?_eq_some_iff.mp hj).1; omega, hj, hbad⟩
    | succ k ih =>
      intro cur inv idx hle hk hlen haddr hids hdone hrest hinv
      have lt : idx.val < cur.val.length := by omega
      have hcanon : ∀ it n, cur.val[idx.val]? = some it → it.address = some (.Concrete n) → Canonical n := by
        intro it n hit ha
        have there := congrArg (·[idx.val]?) haddr
        simp only [Addresses, List.getElem?_map, hit, Option.map_some, ha] at there
        obtain ⟨it', here, same⟩ := Option.map_eq_some_iff.mp there.symm
        exact canon it' (List.mem_of_getElem? here) n (congrArg Prod.fst same)
      obtain ⟨ys, inv1, next, hstep, hnext, hlen1, haddr1, hother, hfi, hinv1⟩ :=
        loop1_step_exact m d parent isPartial items.val cur inv idx lt haddr hids hcanon sound batchOk
      obtain ⟨ticks, out, ht, hrun, hfin⟩ := ih ys inv1 next
        (by omega) (by omega) (hlen1.trans hlen) (haddr1.trans haddr)
        (by
          intro b hb k it here
          by_cases he : k.val = idx.val
          · cases UScalar.val_inj he
            have before := List.getElem?_eq_getElem lt
            rw [(hfi _ it before here).same]
            have kept := hids b hb _ _ before
            exact kept
          · rw [hother k.val he] at here
            exact hids b hb k it here)
        (by
          intro j old new hj ho hn
          by_cases he : j = idx.val
          · subst j
            have ho' : cur.val[idx.val]? = some old := by rw [hrest idx.val (Nat.le_refl _)]; exact ho
            exact hfi old new ho' hn
          · have hj' : j < idx.val := by omega
            rw [hother j he] at hn
            exact hdone j old new hj' ho hn)
        (by
          intro j hj
          rw [hother j (by omega)]
          exact hrest j (by omega))
        (by
          refine hinv1.trans ?_
          constructor
          · rintro (h | ⟨hp, it, hjt, hbad⟩)
            · rcases hinv.mp h with h0 | ⟨hp, j, it, hj, hjt, hbad⟩
              · exact .inl h0
              · rw [← hother j (by omega)] at hjt
                exact .inr ⟨hp, j, it, by omega, hjt, hbad⟩
            · exact .inr ⟨hp, idx.val, it, by omega, hjt, hbad⟩
          · rintro (h0 | ⟨hp, j, it, hj, hjt, hbad⟩)
            · exact .inl (hinv.mpr (.inl h0))
            · by_cases he : j = idx.val
              · subst j; exact .inr ⟨hp, it, hjt, hbad⟩
              · rw [hother j he] at hjt
                exact .inl (hinv.mpr (.inr ⟨hp, j, it, by omega, hjt, hbad⟩)))
      exact ⟨ticks + 1, out, Nat.succ_le_succ ht, .cont hstep hrun, hfin⟩
  obtain ⟨ticks, out, ht, hrun, hfin⟩ := walk items.val.length chosen initial ⟨0, by decide⟩
    (Nat.zero_le _) (by simp) count addressed (fun b hb => picked.identified hb) (by simp) (by simp) (by simp)
  have budget : ticks ≤ LoopBound.steps (chosen, initial, (⟨0, by decide⟩ : Std.Usize)) := by
    simp only [LoopBound.steps]
    have := chosen.bound
    omega
  have hcall : request.bind_message_with_aliases_loop1 d.rpc d.input d.disposition d.effect
      d.requirements d.address d.batch d.item_filter d.server_streaming d.writer
      m chosen initial parent isPartial ⟨0, by decide⟩ = .ok out := hrun.iterate_eq budget
  refine of_total ⟨out, hcall, hfin⟩ ?_
  rintro a b ha hb
  have hlen : a.1.val.length = b.1.val.length := ha.count.trans hb.count.symm
  have hitems : a.1 = b.1 := Slice.val_inj (List.ext_getElem? fun j => by
    by_cases hj : j < items.val.length
    · let old := items.val[j]'hj
      have hold : items.val[j]? = some old := List.getElem?_eq_getElem hj
      have hj_a : j < a.1.val.length := by rw [ha.count]; exact hj
      have hj_b : j < b.1.val.length := by rw [hb.count]; exact hj
      let x := a.1.val[j]'hj_a
      let y := b.1.val[j]'hj_b
      have hx : a.1.val[j]? = some x := List.getElem?_eq_getElem hj_a
      have hy : b.1.val[j]? = some y := List.getElem?_eq_getElem hj_b
      let idx : Std.Usize := ⟨j, Nat.lt_trans hj items.bound⟩
      have fa := ha.items idx old x hold hx
      have fb := hb.items idx old y hold hy
      have hid : x.chosen_id = y.chosen_id := by
        have h1 := fa.id; have h2 := fb.id
        unfold IdAfter at h1 h2
        cases hbat : d.batch with
        | none => rw [hbat] at h1 h2; exact h1.trans h2.symm
        | some cfg =>
          rw [hbat] at h1 h2
          obtain ⟨bv, br, hid_ok⟩ := batchOk cfg hbat
          exact Gives.unique (chosen_item m cfg idx (sound_readable sound) ⟨bv, br⟩ hid_ok) h1 h2
      have hinv : x.invalid = y.invalid := Bool.eq_iff_iff.mpr (fa.invalid.trans fb.invalid.symm)
      have hgone : x.allow_missing = y.allow_missing := by
        have h1 := fa.gone; have h2 := fb.gone
        unfold GoneAfter at h1 h2
        cases hbat : d.batch with
        | none => rw [hbat] at h1 h2; exact h1.trans h2.symm
        | some cfg => rw [hbat] at h1 h2; exact Bool.eq_iff_iff.mpr (h1.trans h2.symm)
      have hxy : x = y := by
        have hc := fa.checks.trans fb.checks.symm
        have ha' := fa.address.trans fb.address.symm
        have hh := fa.hidden.trans fb.hidden.symm
        exact congr (congr (congr (congr (congr (congrArg request.Item.mk hid) hc) ha') hh) hgone) hinv
      rw [hx, hy, hxy]
    · rw [List.getElem?_eq_none (by rw [ha.count]; omega),
          List.getElem?_eq_none (by rw [hb.count]; omega)])
  have hinv_eq : a.2 = b.2 := Bool.eq_iff_iff.mpr (by
    rw [ha.invalid, hb.invalid, hitems])
  exact Prod.ext hitems hinv_eq

/-! ## 7. Complete `FullPlan` and `message_exact` -/

def FullPlan (d : descriptor.Method) (m : request.Message)
    (aliases : alias.Aliases) (plan : request.Plan) : Prop :=
  ∃ (afterReq : ChecksAndItems) (writerOut : WriterOutput) (op2 : alloc.vec.Vec request.Check)
    (items2 items3 items4 : ItemVector) (blank : Option request.Item) (parent : Option request.Check)
    (isPartial : Bool) (items5 : ItemVector) (invalid : Bool) (target : Option request.Address × Bool)
    (allow validate : Bool) (mask : Option (alloc.vec.Vec Str)),
    ReqLoopOf m d aliases afterReq ∧
    WriterAppliedOf m d aliases afterReq writerOut ∧
    HoistedMaskOf m d mask ∧
    (allow = true ↔ Flag m (Str.ofBytes [97,108,108,111,119,95,109,105,115,115,105,110,103]).bytes.val) ∧
    (validate = true ↔ Flag m (Str.ofBytes [118,97,108,105,100,97,116,101,95,111,110,108,121]).bytes.val) ∧
    Pick (allow = true ∧ Standard d .Update) (Reported d writerOut.2.1.val) (· = writerOut.2.1.val) op2.val ∧
    BatchReserved m d writerOut.2.2.1.val items2 ∧
    BindItemAddressesOf m d aliases items2.val items3.val ∧
    (if IsEmptyBatch m d then blank = items3.val.getLast? ∧ items4.val = items3.val.dropLast
     else items4 = items3 ∧ blank = none) ∧
    BatchParent AddressRead m d aliases parent ∧
    (isPartial = true ↔ IsPartial d m) ∧
    FinalItems m d (ItemDefect (HoistedConflict m) m d parent items4.val isPartial) items4.val isPartial writerOut.1 (items5, invalid) ∧
    SingularTargetOf m d aliases target ∧
    plan = ⟨op2, items5, Str.ofBytes [], writerOut.2.2.2, mask, blank, target.1, target.2, parent, isPartial, allow, validate, invalid⟩

def FullBodyUnder (json : BodyMeaning) :=
  Binder.BodyPlan json Binder.RootText FullPlan

/-- What a server binds: the aliases are those its host verified. -/
abbrev FullBody (json : BodyMeaning) : Enforcement.Binding :=
  fun c d call aliases => FullBodyUnder json c d call (.Verified aliases)

theorem message_exact
    {c : descriptor.Catalog} (facts : SchemaRules.CatalogFacts c) (live : Resident c)
    {d : descriptor.Method} (mem : d ∈ c.methods.val)
    (m : request.Message) (sound : Sound m)
    (aliases : alias.Aliases) (targets : PlanNames.Targets aliases)
    (paths : MethodPaths d) (named : MethodNamed d) :
    Gives Eq (request.bind_message_with_aliases d m aliases) (FullPlan d m aliases) := by
  have read := sound_readable sound
  have hsmall := facts.methods d mem
  have hd_live := method_live live mem
  have hUsize2 : Storage.userEnd + 2 < UScalarTy.Usize.size := by decide
  have hUsize256 : Storage.userEnd + 256 < UScalarTy.Usize.size := by decide
  have hIsize : Storage.userEnd ≤ Aeneas.Bounded.Capacity.isizeMax := by decide
  have hUsizeSelf : Storage.userEnd + Storage.userEnd + 2 < UScalarTy.Usize.size := by decide
  -- Loop 0
  have hreq_gives := req_loop_exact facts live mem m sound aliases targets paths
  obtain ⟨_, _, hreq_run, rfl, hreq_law⟩ := hreq_gives
  obtain ⟨afterReq, haReq, rfl⟩ := (hreq_law _).mpr rfl
  have hbw : BeforeWriter d MessageCap afterReq := before_writer_of_req_loop live mem sound haReq
  -- Writer stage
  have hroom : WriterRoom d MessageCap := writer_room_of_small hsmall
  have hready : WriterReady m d aliases MessageCap :=
    writer_ready_of_catalog facts live mem sound targets paths named
  have hwlaw := writer_law m d aliases MessageCap hready
  obtain ⟨mask, _, hmask_run, rfl, hmask_law⟩ := hoisted_mask_exact m d sound
  have hmask := (hmask_law mask).mpr rfl
  have hwriter_gives := hwlaw.apply mask afterReq hmask hroom hbw
  obtain ⟨writerOut, _, hwriter_run, rfl, hwriter_law⟩ := hwriter_gives
  have hwa := (hwriter_law writerOut).mpr rfl
  have haw : AfterWriter d MessageCap writerOut := hwlaw.bounds afterReq writerOut hbw hwa
  -- Flags
  let allowName := (Str.ofBytes [97,108,108,111,119,95,109,105,115,115,105,110,103]).bytes
  let validateName := (Str.ofBytes [118,97,108,105,100,97,116,101,95,111,110,108,121]).bytes
  obtain ⟨allow, _, hallow_run, rfl, hallow_law⟩ := flag m read.tree allowName
  have hallow := (hallow_law allow).mpr rfl
  obtain ⟨validate, _, hval_run, rfl, hval_law⟩ := flag m read.tree validateName
  have hval := (hval_law validate).mpr rfl
  -- Report update
  have hrep_gives := report_update_tail_exact d allow writerOut.2.1
  obtain ⟨op2, _, hrep_run, rfl, hrep_law⟩ := hrep_gives
  have hrep := (hrep_law op2).mpr rfl
  -- Batch path facts
  have hbatch_items : ∀ cfg, d.batch = some cfg →
      Utf8Valid cfg.items.bytes.val ∧ cfg.items.bytes.val.length + 2 < UScalarTy.Usize.size := by
    intro cfg hb
    have hlen := Nat.le_trans (by
      unfold Etag.StorageCost.batchCost Etag.StorageCost.text; omega :
      cfg.items.bytes.val.length ≤ Etag.StorageCost.batchCost cfg)
      (Nat.le_trans (batch_cost_le hb) hd_live)
    exact ⟨(paths.batch cfg hb).1, by omega⟩
  have hbatch_all : ∀ cfg, d.batch = some cfg →
      Utf8Valid cfg.items.bytes.val ∧ cfg.items.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      ∀ id, cfg.item_id = some id →
        Utf8Valid id.bytes.val ∧ id.bytes.val.length + 1 < UScalarTy.Usize.size := by
    intro cfg hb
    obtain ⟨hv, hr⟩ := hbatch_items cfg hb
    refine ⟨hv, hr, fun id hid => ?_⟩
    have hlen : id.bytes.val.length ≤ Etag.StorageCost.batchCost cfg := by
      simp only [Etag.StorageCost.batchCost, hid, Etag.StorageCost.optional, Etag.StorageCost.text]
      omega
    have hlen' := Nat.le_trans hlen (Nat.le_trans (batch_cost_le hb) hd_live)
    exact ⟨(paths.batch cfg hb).2.2 id hid, by omega⟩
  -- reserve_items
  have hres_gives := reserve_batch d m read.tree writerOut.2.2.1 hbatch_items
  obtain ⟨items2, _, hres_run, rfl, hres_law⟩ := hres_gives
  have hres := (hres_law items2).mpr rfl
  have hres_p := reserve_items_preserves sound hres haw.checks.count haw.checks.items
    haw.checks.itemCount haw.checks.unnamed haw.checks.noIDs
  -- bind_item_addresses
  have haddr_paths : ∀ addr p, d.address = some addr → PathOf addr.binding p →
      Utf8Valid p.bytes.val ∧
      p.bytes.val.length + p.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      p.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax := by
    intro addr p ha hp
    have hlen := Nat.le_trans (bindCost_path_le hp) (Nat.le_trans (address_bindCost_le ha) hd_live)
    exact ⟨paths.address addr ha p hp, by omega, by omega⟩
  have haddr_wild : ∀ addr, d.address = some addr →
      addr.binding.wildcard_variables.val.length + 256 < UScalarTy.Usize.size := by
    intro addr ha
    have hlen := Nat.le_trans (bindCost_wild_le addr.binding) (Nat.le_trans (address_bindCost_le ha) hd_live)
    omega
  have hbia_gives := bind_item_addresses_exact m d items2 aliases read haddr_paths targets haddr_wild
  obtain ⟨items3, _, hbia_run, rfl, hbia_law⟩ := hbia_gives
  have hbia := (hbia_law items3).mpr rfl
  have hbia_p := bindItemAddressesOf_preserves hbia
    (fun it hit _ e => by rw [hres_p.2.2.2.2.1 it hit] at e; cases e)
    hres_p.2.2.1 hres_p.2.2.2.2.2
  -- is_empty_batch + pop
  have hemp_gives := empty_batch_exact m d read.tree hbatch_items
  obtain ⟨isEmpty, _, hemp_run, rfl, hemp_law⟩ := hemp_gives
  have hemp := (hemp_law isEmpty).mpr rfl
  have hpop_step : ∃ items4 blank,
      (if isEmpty then do
        let (blank1, items5) ← alloc.vec.Vec.pop items3
        Result.ok (items5, blank1)
      else Result.ok (items3, (none : Option request.Item))) = .ok (items4, blank) ∧
      (if IsEmptyBatch m d then blank = items3.val.getLast? ∧ items4.val = items3.val.dropLast
       else items4 = items3 ∧ blank = none) := by
    cases isEmpty with
    | false =>
      have hno : ¬ IsEmptyBatch m d := mt hemp.mpr Bool.false_ne_true
      exact ⟨items3, none, rfl, by simp [hno]⟩
    | true =>
      have hyes : IsEmptyBatch m d := hemp.mp rfl
      obtain ⟨⟨blank1, items5⟩, hpop_run, hlast, hdrop⟩ := Triple.total (Triple.pop_spec items3) trivial
      exact ⟨items5, blank1, by simp only [ite_true, hpop_run, bind_ok],
        by rw [ite_eq_left hyes]; exact ⟨hlast, hdrop⟩⟩
  obtain ⟨items4, blank, hpop_run, hpop⟩ := hpop_step
  have hitems4_canon : ∀ it ∈ items4.val, ∀ n, it.address = some (.Concrete n) → Canonical n := by
    intro it hit
    by_cases he : IsEmptyBatch m d
    · rw [ite_eq_left he] at hpop
      rw [hpop.2] at hit
      exact hbia_p.1 it (mem_of_mem_dropLast hit)
    · rw [ite_eq_right he] at hpop
      rw [hpop.1] at hit
      exact hbia_p.1 it hit
  -- batch_parent
  have hbp_gives := batch_parent AddressRead m d aliases (fun cfg b hb hpar r _ =>
    direct m read b r.permission aliases
      (fun p hp => by
        have hbc : Etag.StorageCost.bindCost b ≤ Etag.StorageCost.batchCost cfg := by
          unfold Etag.StorageCost.batchCost; rw [hpar]; unfold Etag.StorageCost.optional; dsimp only; omega
        have hlen := Nat.le_trans (bindCost_path_le hp) (Nat.le_trans hbc (Nat.le_trans (batch_cost_le hb) hd_live))
        exact ⟨(paths.batch cfg hb).2.1 b p hpar hp, by omega⟩)
      targets
      (by
        have hbc : Etag.StorageCost.bindCost b ≤ Etag.StorageCost.batchCost cfg := by
          unfold Etag.StorageCost.batchCost; rw [hpar]; unfold Etag.StorageCost.optional; dsimp only; omega
        have hlen := Nat.le_trans (bindCost_wild_le b) (Nat.le_trans hbc (Nat.le_trans (batch_cost_le hb) hd_live))
        omega))
  obtain ⟨parent, _, hbp_run, rfl, hbp_law⟩ := hbp_gives
  have hbp := (hbp_law parent).mpr rfl
  -- batch_partial
  have hpar_gives := partial_batch d m read
  obtain ⟨isPartial, _, hpar_run, rfl, hpar_law⟩ := hpar_gives
  have hpar := (hpar_law isPartial).mpr rfl
  -- loop 1
  obtain ⟨chosen, hchoose_run, hfin_gives⟩ :=
    finalize_items_exact m d parent isPartial items4 writerOut.1 hitems4_canon sound hbatch_all
  have hfin_once := hfin_gives
  obtain ⟨⟨items5, invalid⟩, _, hfin_run, rfl, hfin_law⟩ := hfin_gives
  have hfin := (hfin_law (items5, invalid)).mpr rfl
  -- singular_target
  have hst_gives := singular_target_exact m d aliases read targets (fun a ha =>
    ⟨fun p hp => ⟨(haddr_paths a p ha hp).1, by have := (haddr_paths a p ha hp).2.1; omega⟩,
     haddr_wild a ha⟩)
  obtain ⟨target, _, hst_run, rfl, hst_law⟩ := hst_gives
  have hst := (hst_law target).mpr rfl
  -- Assemble plan
  let expected : request.Plan :=
    ⟨op2, items5, Str.ofBytes [], writerOut.2.2.2, mask, blank, target.1, target.2, parent, isPartial, allow, validate, invalid⟩
  have hd_eta : descriptor.Method.mk d.rpc d.input d.disposition d.effect d.requirements d.address
      d.batch d.item_filter d.server_streaming d.writer = d := by cases d; rfl
  have hcall : request.bind_message_with_aliases d m aliases = .ok expected := by
    unfold request.bind_message_with_aliases
    rw [hreq_run, bind_ok]
    dsimp only [CollectedAs]
    simp only [hd_eta, hmask_run, hwriter_run, bind_ok, lift]
    change (request.flag m allowName >>= _) = _
    rw [hallow_run, bind_ok]
    by_cases ha : allow = true
    case' pos =>
      obtain ⟨isUpdate, _, hstd_run, rfl, _⟩ := standard d .Update
      simp only [ha, ite_true, hstd_run, bind_ok] at hrep_run ⊢
      cases isUpdate
      case' false =>
        simp only [Bool.false_eq_true, ite_false] at hrep_run ⊢
        cases hrep_run
      case' true =>
        simp only [ite_true] at hrep_run ⊢
        rw [hrep_run, bind_ok]
    case' neg =>
      simp only [ite_eq_right ha] at hrep_run ⊢
      cases hrep_run
    all_goals
      simp only [hres_run, bind_ok, hbia_run, hemp_run]
      cases isEmpty with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hpop_run ⊢
        cases hpop_run
        rw [hbp_run, bind_ok, hpar_run, bind_ok, hchoose_run, bind_ok, hfin_run, bind_ok,
          alloc.string.String.new, hst_run]
        change (request.flag m allowName >>= _) = _
        rw [hallow_run, bind_ok]
        change (request.flag m validateName >>= _) = _
        rw [hval_run, bind_ok]
        rfl
      | true =>
        simp only [ite_true] at hpop_run ⊢
        obtain ⟨⟨blank1, items5'⟩, hvec_pop, hfin_pop⟩ := Follow.passed hpop_run
        cases hfin_pop
        rw [hvec_pop, bind_ok, hbp_run, bind_ok, hpar_run, bind_ok, hchoose_run, bind_ok, hfin_run, bind_ok,
          alloc.string.String.new, hst_run]
        change (request.flag m allowName >>= _) = _
        rw [hallow_run, bind_ok]
        change (request.flag m validateName >>= _) = _
        rw [hval_run, bind_ok]
        rfl
  refine of_total ⟨expected, hcall,
    afterReq, writerOut, op2, items2, items3, items4, blank, parent, isPartial, items5, invalid, target, allow, validate, mask,
    haReq, hwa, hmask, hallow, hval, hrep, hres, hbia, hpop, hbp, hpar, hfin, hst, rfl⟩ ?_
  rintro a b
    ⟨arA, woA, opA, i2A, i3A, i4A, blA, paA, ipA, i5A, ivA, tgA, alA, vaA, mkA,
     hA1, hA2, hmA, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10, hA11, hA12, rfl⟩
    ⟨arB, woB, opB, i2B, i3B, i4B, blB, paB, ipB, i5B, ivB, tgB, alB, vaB, mkB,
     hB1, hB2, hmB, hB3, hB4, hB5, hB6, hB7, hB8, hB9, hB10, hB11, hB12, rfl⟩
  have har_eqA : arA = afterReq := by
    have h1 := (hreq_law (CollectedAs d arA)).mp ⟨arA, hA1, rfl⟩
    simp only [CollectedAs, Prod.mk.injEq, true_and] at h1
    exact Prod.ext h1.1 h1.2
  have har_eqB : arB = afterReq := by
    have h2 := (hreq_law (CollectedAs d arB)).mp ⟨arB, hB1, rfl⟩
    simp only [CollectedAs, Prod.mk.injEq, true_and] at h2
    exact Prod.ext h2.1 h2.2
  subst arA; subst arB
  have hwo_eqA : woA = writerOut := Gives.unique (hwlaw.apply mask afterReq hmask hroom hbw) hA2 hwa
  have hwo_eqB : woB = writerOut := Gives.unique (hwlaw.apply mask afterReq hmask hroom hbw) hB2 hwa
  subst woA; subst woB
  cases hoisted_mask_unique hmA hmB
  have hal_eqA : alA = allow := (hallow_law alA).mp hA3
  have hal_eqB : alB = allow := (hallow_law alB).mp hB3
  subst alA; subst alB
  have hva_eqA : vaA = validate := (hval_law vaA).mp hA4
  have hva_eqB : vaB = validate := (hval_law vaB).mp hB4
  subst vaA; subst vaB
  have hop_eq : opA = opB := Gives.unique (report_update_tail_exact d allow writerOut.2.1) hA5 hB5
  subst opB
  have hi2_eqA : i2A = items2 := Gives.unique (reserve_batch d m read.tree writerOut.2.2.1 hbatch_items) hA6 hres
  have hi2_eqB : i2B = items2 := Gives.unique (reserve_batch d m read.tree writerOut.2.2.1 hbatch_items) hB6 hres
  subst i2A; subst i2B
  have hi3_eqA : i3A = items3 :=
    Gives.unique (bind_item_addresses_exact m d items2 aliases read haddr_paths targets haddr_wild) hA7 hbia
  have hi3_eqB : i3B = items3 :=
    Gives.unique (bind_item_addresses_exact m d items2 aliases read haddr_paths targets haddr_wild) hB7 hbia
  subst i3A; subst i3B
  have hpop_eqA : i4A = items4 ∧ blA = blank := by
    by_cases he : IsEmptyBatch m d
    · rw [ite_eq_left he] at hA8 hpop
      exact ⟨Slice.val_inj (hA8.2.trans hpop.2.symm), hA8.1.trans hpop.1.symm⟩
    · rw [ite_eq_right he] at hA8 hpop
      exact ⟨hA8.1.trans hpop.1.symm, hA8.2.trans hpop.2.symm⟩
  have hpop_eqB : i4B = items4 ∧ blB = blank := by
    by_cases he : IsEmptyBatch m d
    · rw [ite_eq_left he] at hB8 hpop
      exact ⟨Slice.val_inj (hB8.2.trans hpop.2.symm), hB8.1.trans hpop.1.symm⟩
    · rw [ite_eq_right he] at hB8 hpop
      exact ⟨hB8.1.trans hpop.1.symm, hB8.2.trans hpop.2.symm⟩
  rw [hpop_eqA.1] at hA11
  rw [hpop_eqB.1] at hB11
  rw [hpop_eqA.2, hpop_eqB.2]
  have hpa_eqA : paA = parent := by
    refine Gives.unique (batch_parent AddressRead m d aliases (fun cfg b hb hpar r _ =>
      direct m read b r.permission aliases
        (fun p hp => by
          have hbc : Etag.StorageCost.bindCost b ≤ Etag.StorageCost.batchCost cfg := by
            unfold Etag.StorageCost.batchCost; rw [hpar]; unfold Etag.StorageCost.optional; dsimp only; omega
          have hlen := Nat.le_trans (bindCost_path_le hp) (Nat.le_trans hbc (Nat.le_trans (batch_cost_le hb) hd_live))
          exact ⟨(paths.batch cfg hb).2.1 b p hpar hp, by omega⟩)
        targets
        (by
          have hbc : Etag.StorageCost.bindCost b ≤ Etag.StorageCost.batchCost cfg := by
            unfold Etag.StorageCost.batchCost; rw [hpar]; unfold Etag.StorageCost.optional; dsimp only; omega
          have hlen := Nat.le_trans (bindCost_wild_le b) (Nat.le_trans hbc (Nat.le_trans (batch_cost_le hb) hd_live))
          omega))) hA9 hbp
  have hpa_eqB : paB = parent := by
    refine Gives.unique (batch_parent AddressRead m d aliases (fun cfg b hb hpar r _ =>
      direct m read b r.permission aliases
        (fun p hp => by
          have hbc : Etag.StorageCost.bindCost b ≤ Etag.StorageCost.batchCost cfg := by
            unfold Etag.StorageCost.batchCost; rw [hpar]; unfold Etag.StorageCost.optional; dsimp only; omega
          have hlen := Nat.le_trans (bindCost_path_le hp) (Nat.le_trans hbc (Nat.le_trans (batch_cost_le hb) hd_live))
          exact ⟨(paths.batch cfg hb).2.1 b p hpar hp, by omega⟩)
        targets
        (by
          have hbc : Etag.StorageCost.bindCost b ≤ Etag.StorageCost.batchCost cfg := by
            unfold Etag.StorageCost.batchCost; rw [hpar]; unfold Etag.StorageCost.optional; dsimp only; omega
          have hlen := Nat.le_trans (bindCost_wild_le b) (Nat.le_trans hbc (Nat.le_trans (batch_cost_le hb) hd_live))
          omega))) hB9 hbp
  subst paA; subst paB
  have hip_eqA : ipA = isPartial := (hpar_law ipA).mp hA10
  have hip_eqB : ipB = isPartial := (hpar_law ipB).mp hB10
  subst ipA; subst ipB
  have hf_eq : (i5A, ivA) = (i5B, ivB) :=
    Gives.unique hfin_once hA11 hB11
  cases hf_eq
  have htg_eq : tgA = tgB :=
    Gives.unique (singular_target_exact m d aliases read targets (fun a ha =>
      ⟨fun p hp => ⟨(haddr_paths a p ha hp).1, by have := (haddr_paths a p ha hp).2.1; omega⟩,
       haddr_wild a ha⟩)) hA12 hB12
  subst tgB
  rfl

/-! ## 8. Plan input, unconditional counts, and residency -/

theorem full_plan_input {c : descriptor.Catalog} (facts : SchemaRules.CatalogFacts c) (live : Resident c)
    {d : descriptor.Method} (mem : d ∈ c.methods.val)
    {m : request.Message} (sound : Sound m)
    {aliases : alias.Aliases} (targets : PlanNames.Targets aliases)
    (paths : MethodPaths d) (named : MethodNamed d)
    {plan : request.Plan} (h : FullPlan d m aliases plan) :
    PlanLaw.PlanInput plan := by
  have read := sound_readable sound
  obtain ⟨afterReq, writerOut, op2, items2, items3, items4, blank, parent, isPartial, items5, invalid, target, allow, validate, _,
    hreq, hwa, _, _, _, hrep, hres, hbia, hpop, hbp, _, hfin, hst, rfl⟩ := h
  have hbw := before_writer_of_req_loop live mem sound hreq
  have hready := writer_ready_of_catalog facts live mem sound targets paths named
  have haw := (writer_law m d aliases MessageCap hready).bounds afterReq writerOut hbw hwa
  have hop_in : ∀ c ∈ op2.val, Enforcement.CheckInput c := by
    rcases hrep with ⟨_, hr⟩ | ⟨_, eq⟩
    · exact reported_check_input live mem hr haw.checks.operation
    · rw [eq]; exact haw.checks.operation
  have hres_p := reserve_items_preserves sound hres haw.checks.count haw.checks.items
    haw.checks.itemCount haw.checks.unnamed haw.checks.noIDs
  have hbia_p := bindItemAddressesOf_preserves hbia
    (fun it hit _ e => by rw [hres_p.2.2.2.2.1 it hit] at e; cases e)
    hres_p.2.2.1 hres_p.2.2.2.2.2
  have h4_sub : ∀ it ∈ items4.val, it ∈ items3.val := by
    intro it hit
    by_cases he : IsEmptyBatch m d
    · rw [ite_eq_left he] at hpop; rw [hpop.2] at hit; exact mem_of_mem_dropLast hit
    · rw [ite_eq_right he] at hpop; rw [hpop.1] at hit; exact hit
  have hblank_in : ∀ it, blank = some it → ∀ c ∈ it.checks.val, Enforcement.CheckInput c := by
    intro it heq
    by_cases he : IsEmptyBatch m d
    · rw [ite_eq_left he] at hpop; rw [hpop.1] at heq
      exact hbia_p.2.1 it (List.mem_of_getLast? heq)
    · rw [ite_eq_right he] at hpop; rw [hpop.2] at heq; cases heq
  have hitems5_in : ∀ it ∈ items5.val, ∀ c ∈ it.checks.val, Enforcement.CheckInput c := by
    intro it hit
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hit
    have hj4 : j < items4.val.length := by rw [← hfin.count]; exact (List.getElem?_eq_some_iff.mp hj).1
    let old := items4.val[j]'hj4
    have hold : items4.val[j]? = some old := List.getElem?_eq_getElem hj4
    have hfi := hfin.items ⟨j, Nat.lt_trans hj4 items4.bound⟩ old it hold hj
    rw [hfi.checks]
    exact hbia_p.2.1 old (h4_sub old (List.mem_of_getElem? hold))
  have hitems5_canon : ∀ it ∈ items5.val, ∀ n, it.address = some (.Concrete n) → Canonical n := by
    intro it hit n hn
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hit
    have hj4 : j < items4.val.length := by rw [← hfin.count]; exact (List.getElem?_eq_some_iff.mp hj).1
    let old := items4.val[j]'hj4
    have hold : items4.val[j]? = some old := List.getElem?_eq_getElem hj4
    have hfi := hfin.items ⟨j, Nat.lt_trans hj4 items4.bound⟩ old it hold hj
    rw [hfi.address] at hn
    exact hbia_p.1 old (h4_sub old (List.mem_of_getElem? hold)) n hn
  refine ⟨hop_in, hitems5_in, hblank_in, ?_, ?_, hitems5_canon⟩
  · intro c hc
    dsimp only at hc
    rw [hc] at hbp
    exact batch_parent_input hbp read
      (fun r hr => requirement_key_live live mem hr)
      (fun _ _ _ h => address_real h)
  · intro n hn
    exact singular_target_input live mem read hst hn

theorem full_plan_counts {c : descriptor.Catalog} (facts : SchemaRules.CatalogFacts c) (live : Resident c)
    {d : descriptor.Method} (mem : d ∈ c.methods.val)
    {m : request.Message} (sound : Sound m)
    {aliases : alias.Aliases} (targets : PlanNames.Targets aliases)
    (paths : MethodPaths d) (named : MethodNamed d)
    {plan : request.Plan} (h : FullPlan d m aliases plan) :
    plan.operation.val.length ≤ d.requirements.val.length + 2 * WriterGuards d ∧
    plan.items.val.length ≤ MessageCap ∧
    (∀ it ∈ plan.items.val, it.checks.val.length ≤ 2 * d.requirements.val.length + 4 * WriterGuards d) ∧
    Enforcement.CheckCount plan.items.val ≤
      plan.items.val.length * (2 * d.requirements.val.length + 4 * WriterGuards d) ∧
    (∀ it, plan.blank = some it → it.checks.val.length ≤ 2 * d.requirements.val.length + 4 * WriterGuards d) := by
  obtain ⟨afterReq, writerOut, op2, items2, items3, items4, blank, parent, isPartial, items5, invalid, target, allow, validate, _,
    hreq, hwa, _, _, _, hrep, hres, hbia, hpop, _, _, hfin, _, rfl⟩ := h
  have hbw := before_writer_of_req_loop live mem sound hreq
  have hready := writer_ready_of_catalog facts live mem sound targets paths named
  have haw := (writer_law m d aliases MessageCap hready).bounds afterReq writerOut hbw hwa
  have hop_len : op2.val.length = writerOut.2.1.val.length := by
    rcases hrep with ⟨_, ⟨_, _, _, eq⟩ | ⟨_, eq⟩⟩ | ⟨_, eq⟩ <;> simp [eq]
  have hres_p := reserve_items_preserves sound hres haw.checks.count haw.checks.items
    haw.checks.itemCount haw.checks.unnamed haw.checks.noIDs
  have hbia_len : items3.val.length ≤ MessageCap := by
    unfold BindItemAddressesOf at hbia
    cases hd : d.address with
    | none => rw [hd] at hbia; rw [hbia]; exact hres_p.1
    | some addr =>
      simp only [hd] at hbia
      split at hbia
      · obtain ⟨_, _, count, hcount, hnamed⟩ := hbia
        have hc := positionsFor_le_cap sound hcount
        have hp := (namedItemsOf_preserves hnamed
          (fun it hit _ e => by rw [hres_p.2.2.2.2.1 it hit] at e; cases e)
          hres_p.2.2.1 hres_p.2.2.2.2.2).1
        rw [hp]
        split <;> omega
      · rw [hbia]; exact hres_p.1
  have hbia_p := bindItemAddressesOf_preserves hbia
    (fun it hit _ e => by rw [hres_p.2.2.2.2.1 it hit] at e; cases e)
    hres_p.2.2.1 hres_p.2.2.2.2.2
  have h4_len : items4.val.length ≤ MessageCap := by
    by_cases he : IsEmptyBatch m d
    · rw [ite_eq_left he] at hpop; rw [hpop.2, List.length_dropLast]; omega
    · rw [ite_eq_right he] at hpop; rw [hpop.1]; exact hbia_len
  have h4_sub : ∀ it ∈ items4.val, it ∈ items3.val := by
    intro it hit
    by_cases he : IsEmptyBatch m d
    · rw [ite_eq_left he] at hpop; rw [hpop.2] at hit; exact mem_of_mem_dropLast hit
    · rw [ite_eq_right he] at hpop; rw [hpop.1] at hit; exact hit
  have h_blank : ∀ it, blank = some it → it ∈ items3.val := by
    intro it here
    by_cases he : IsEmptyBatch m d
    · rw [ite_eq_left he] at hpop; exact List.mem_of_getLast? (hpop.1.symm.trans here)
    · rw [ite_eq_right he] at hpop; rw [hpop.2] at here; cases here
  have h5_K : ∀ it ∈ items5.val, it.checks.val.length ≤ 2 * d.requirements.val.length + 4 * WriterGuards d := by
    intro it hit
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hit
    have hj4 : j < items4.val.length := by rw [← hfin.count]; exact (List.getElem?_eq_some_iff.mp hj).1
    let old := items4.val[j]'hj4
    have hold : items4.val[j]? = some old := List.getElem?_eq_getElem hj4
    have hfi := hfin.items ⟨j, Nat.lt_trans hj4 items4.bound⟩ old it hold hj
    rw [hfi.checks]
    exact hbia_p.2.2.2.1 _ hres_p.2.2.2.1 old (h4_sub old (List.mem_of_getElem? hold))
  exact ⟨by rw [hop_len]; exact haw.checks.opCount,
    by rw [hfin.count]; exact h4_len,
    h5_K,
    checkCount_le_mul h5_K,
    fun it here => hbia_p.2.2.2.1 _ hres_p.2.2.2.1 it (h_blank it here)⟩

theorem full_plan_resident_of_counts {d : descriptor.Method} {plan : request.Plan}
    (hop : plan.operation.val.length ≤ d.requirements.val.length + 2 * WriterGuards d)
    (hcc : Enforcement.CheckCount plan.items.val ≤
      plan.items.val.length * (2 * d.requirements.val.length + 4 * WriterGuards d))
    (fits : (d.requirements.val.length + 2 * WriterGuards d) +
      plan.items.val.length * (2 * d.requirements.val.length + 4 * WriterGuards d) +
      plan.items.val.length ≤ Storage.userEnd) :
    Enforcement.PlanResident plan := by
  unfold Enforcement.PlanResident
  omega

/-! ## 9. Body-level theorems and `Enforcement.BoundOn` -/

theorem reads_body_sound {c : descriptor.Catalog} [NameTables.Indexed c.schema] {d : descriptor.Method}
    {call : request.Call} {json : BodyMeaning} {m : request.Message}
    (jsonSound : call.encoding = .ProtoJson → ∀ m, json c.schema d call.body m → Sound m)
    (reads : ReadsBody json c.schema d call m) : Sound m := by
  unfold ReadsBody at reads
  cases he : call.encoding
  · rw [he] at reads
    have hdec : request.binary.decode c.schema d call.body = .ok (.Ok m) :=
      (BinaryRules.decode_exact c.schema d call.body m).mpr reads
    obtain ⟨r, hr, hpost⟩ := Triple.total (DecodedSound.binary_spec c.schema d call.body) trivial
    rw [hdec] at hr
    cases Result.ok.inj hr
    exact hpost m rfl
  · rw [he] at reads
    exact jsonSound he m reads

theorem bind_full_exact {c : descriptor.Catalog} (facts : SchemaRules.CatalogFacts c) (live : Resident c)
    (d : descriptor.Method) (mem : d ∈ c.methods.val) (call : request.Call) (aliases : alias.Aliases)
    (targets : PlanNames.Targets aliases)
    (paths : MethodPaths d) (named : MethodNamed d)
    (json : BodyMeaning)
    (jsonExact : call.encoding = .ProtoJson →
      Gives Enforcement.Decoded (request.json.decode c.schema d call.body) (DecodedAs (json c.schema d call.body)))
    (jsonSound : call.encoding = .ProtoJson → ∀ m, json c.schema d call.body m → Sound m) :
    Gives Enforcement.Decoded (request.bind_with_aliases c d call aliases)
      (FullBodyUnder json c d call aliases) :=
  have := facts.indexed
  bind_exact_between live d call aliases json RootText FullPlan jsonExact
    (fun m hm => message_exact facts live mem m (reads_body_sound jsonSound hm) aliases targets paths named)
    (fun _ hm _ made =>
      have input := full_plan_input facts live mem (reads_body_sound jsonSound hm) targets paths named made
      ⟨input.target, input.itemTargets⟩)
    (fun _ hm _ _ _ _ res _ _ field =>
      chosen_text live (sound_readable (reads_body_sound jsonSound hm)) res field)

theorem bind_full_input {c : descriptor.Catalog} (facts : SchemaRules.CatalogFacts c) (live : Resident c)
    {d : descriptor.Method} (mem : d ∈ c.methods.val)
    {call : request.Call} {aliases : alias.Aliases}
    (targets : PlanNames.Targets aliases)
    (paths : MethodPaths d) (named : MethodNamed d)
    {json : BodyMeaning}
    (jsonSound : call.encoding = .ProtoJson → ∀ m, json c.schema d call.body m → Sound m)
    {plan : request.Plan} (made : FullBodyUnder json c d call aliases (some plan)) :
    PlanLaw.PlanInput plan :=
  have := facts.indexed
  PlanLaw.body_plan_input made (fun _ reads _ base =>
    full_plan_input facts live mem (reads_body_sound jsonSound reads) targets paths named base)

theorem bind_full_resident {c : descriptor.Catalog} (facts : SchemaRules.CatalogFacts c) (live : Resident c)
    {d : descriptor.Method} (mem : d ∈ c.methods.val)
    {call : request.Call} {aliases : alias.Aliases}
    (targets : PlanNames.Targets aliases)
    (paths : MethodPaths d) (named : MethodNamed d)
    {json : BodyMeaning}
    (jsonSound : call.encoding = .ProtoJson → ∀ m, json c.schema d call.body m → Sound m)
    {plan : request.Plan} (made : FullBodyUnder json c d call aliases (some plan))
    (fits : (d.requirements.val.length + 2 * WriterGuards d) +
      plan.items.val.length * (2 * d.requirements.val.length + 4 * WriterGuards d) +
      plan.items.val.length ≤ Storage.userEnd) :
    Enforcement.PlanResident plan := by
  have := facts.indexed
  obtain ⟨m, reads, base, hbase, hfin⟩ := made
  have ⟨hop_eq, hit_eq, hcc_eq⟩ := Enforcement.finalized_counts hfin
  have ⟨hop, _, _, hcc, _⟩ := full_plan_counts facts live mem (reads_body_sound jsonSound reads)
    targets paths named hbase
  refine full_plan_resident_of_counts (d := d) ?_ ?_ fits
  · rw [hop_eq]; exact hop
  · rw [hit_eq, hcc_eq]; exact hcc

theorem full_binding {i : FromDescriptors.Installation} {json : BodyMeaning}
    {call : request.Call} {aliases : Enforcement.Mappings}
    (targets : PlanNames.Targets (.Verified aliases))
    (jsonExact : ∀ c, FromDescriptors.Interpreted i (.Ok c) →
      ∀ d ∈ c.methods.val, d.rpc = call.rpc →
      d.disposition = .Requirements → d.requirements.val ≠ [] →
      call.encoding = .ProtoJson →
      Gives Enforcement.Decoded (request.json.decode c.schema d call.body) (DecodedAs (json c.schema d call.body)))
    (jsonSound : ∀ c, FromDescriptors.Interpreted i (.Ok c) →
      ∀ d ∈ c.methods.val, d.rpc = call.rpc →
      d.disposition = .Requirements → d.requirements.val ≠ [] →
      call.encoding = .ProtoJson → ∀ m, json c.schema d call.body m → Sound m)
    (resident : ∀ c, FromDescriptors.Interpreted i (.Ok c) →
      ∀ d ∈ c.methods.val, d.rpc = call.rpc →
      d.disposition = .Requirements → d.requirements.val ≠ [] →
      ∀ p, FullBody json c d call aliases (some p) →
        (d.requirements.val.length + 2 * WriterGuards d) +
          p.items.val.length * (2 * d.requirements.val.length + 4 * WriterGuards d) +
          p.items.val.length ≤ Storage.userEnd) :
    Enforcement.BoundOn i (FullBody json) call aliases := by
  intro c desc live
  have facts := (SchemaRules.catalog_facts desc).2.2.2
  have := facts.indexed
  have minputs := catalog_method_inputs desc
  constructor
  · intro _ d mem eq declared ne
    obtain ⟨paths, named⟩ := minputs d mem
    exact bind_full_exact facts live d mem call (.Verified aliases) targets paths named json
      (jsonExact c desc d mem eq declared ne)
      (jsonSound c desc d mem eq declared ne)
  · intro _ d mem eq declared ne p bound
    obtain ⟨paths, named⟩ := minputs d mem
    have hjs := jsonSound c desc d mem eq declared ne
    have safe := bind_full_input facts live mem targets paths named hjs bound
    have liveP := bind_full_resident facts live mem targets paths named hjs bound
      (resident c desc d mem eq declared ne p bound)
    exact ⟨safe.operation, safe.items, safe.parent, safe.target, safe.itemTargets, liveP⟩

theorem full_binary_binding {i : FromDescriptors.Installation} {rpc : Str}
    {bytes : Slice Std.U8} {aliases : Enforcement.Mappings}
    (targets : PlanNames.Targets (.Verified aliases))
    (resident : ∀ c, FromDescriptors.Interpreted i (.Ok c) →
      ∀ d ∈ c.methods.val, d.rpc = rpc →
      d.disposition = .Requirements → d.requirements.val ≠ [] →
      ∀ p, FullBody (fun s d data => BinaryRules.Reads s d data.val) c d
        (Enforcement.BinaryCall rpc bytes) aliases (some p) →
        (d.requirements.val.length + 2 * WriterGuards d) +
          p.items.val.length * (2 * d.requirements.val.length + 4 * WriterGuards d) +
          p.items.val.length ≤ Storage.userEnd) :
    Enforcement.BoundOn i (FullBody (fun s d data => BinaryRules.Reads s d data.val))
      (Enforcement.BinaryCall rpc bytes) aliases :=
  full_binding targets
    (fun _ _ _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ h => by cases h)
    resident

/-! ## 10. Axiom checks -/

#print axioms empty_batch_exact
#print axioms reserve_items_preserves
#print axioms pop_batch_preserves
#print axioms singular_target_exact
#print axioms singular_target_input
#print axioms before_writer_of_req_loop
#print axioms writer_room_of_small
#print axioms writer_ready_of_catalog
#print axioms loop1_step_exact
#print axioms finalize_items_exact
#print axioms message_exact
#print axioms full_plan_input
#print axioms full_plan_counts
#print axioms full_plan_resident_of_counts
#print axioms bind_full_exact
#print axioms bind_full_input
#print axioms bind_full_resident
#print axioms full_binding
#print axioms full_binary_binding

end AuthzProof.Binder
