module
public import AuthzProof.BindingContainer

/-! The item containers of a method (register.rs `item_containers`): the containers that its
per-item requirements and its address bind, in first-occurrence order, each once.

Contract: index.html §4.2 "Target binding" (line 2873: standard batches bind each item at `names[]`
or at the standard path inside `requests[]`), line 2560 (`[]` expands one repeated field), and the
batch row of the table near line 2978 (the singular method's requirement, per item). The law states
the outcome as relations over the requirement list, not as the Rust loop:
- `Wanted`: each per-item requirement contributes the container its binding names, in order;
  operation-level requirements contribute nothing;
- `AddrWanted`: a per-item address contributes its container, last;
- `Folds`: the names are pushed in turn, a name already present being skipped (the rule that
  `push_unique_text` implements).

Resource assumption (not proved here): the requirement list is shorter than `Usize.size - 1`,
so every `Vec::push` in the walk has room. The law states the exact outcome under that bound. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.ItemContainers
open AuthzProof.BindingContainer AuthzProof.SchemaRules

/-! ## The specification relations -/

/-- The containers a requirement list demands, in requirement order. -/
inductive Wanted : List descriptor.Requirement → List name.Text → Prop
  | nil : Wanted [] []
  | per {r : descriptor.Requirement} {rest : List descriptor.Requirement}
      {cs : List name.Text} {c : name.Text} :
      r.binding.per_item = true → Names r.binding c.val → Wanted rest cs →
        Wanted (r :: rest) (c :: cs)
  | skip {r : descriptor.Requirement} {rest : List descriptor.Requirement}
      {cs : List name.Text} :
      r.binding.per_item = false → Wanted rest cs → Wanted (r :: rest) cs

/-- The containers an address demands: its container when it is per-item. -/
def AddrWanted : Option descriptor.Address → List name.Text → Prop
  | none, cs => cs = []
  | some ad, cs =>
      (ad.binding.per_item = true ∧ ∃ c, Names ad.binding c.val ∧ cs = [c]) ∨
        (ad.binding.per_item = false ∧ cs = [])

/-- `Folds A cs out`: pushing the names `cs` onto `A` in turn, each skipped when already present,
ends at `out`. -/
inductive Folds : List name.Text → List name.Text → List name.Text → Prop
  | nil {A : List name.Text} : Folds A [] A
  | hit {A cs out : List name.Text} {c : name.Text} :
      (∃ x ∈ A, x.val = c.val) → Folds A cs out → Folds A (c :: cs) out
  | miss {A cs out : List name.Text} {c : name.Text} :
      ¬ (∃ x ∈ A, x.val = c.val) → Folds (A ++ [c]) cs out → Folds A (c :: cs) out

theorem folds_nil_iff {A out : List name.Text} : Folds A [] out ↔ out = A := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact Folds.nil

theorem folds_cons_iff {A cs out : List name.Text} {c : name.Text} :
    Folds A (c :: cs) out ↔
      ((∃ x ∈ A, x.val = c.val) ∧ Folds A cs out) ∨
        (¬ (∃ x ∈ A, x.val = c.val) ∧ Folds (A ++ [c]) cs out) := by
  constructor
  · intro h
    cases h with
    | hit hc h' => exact Or.inl ⟨hc, h'⟩
    | miss hc h' => exact Or.inr ⟨hc, h'⟩
  · rintro (⟨hc, h'⟩ | ⟨hc, h'⟩)
    · exact Folds.hit hc h'
    · exact Folds.miss hc h'

theorem wanted_length {xs : List descriptor.Requirement} {cs : List name.Text}
    (h : Wanted xs cs) : cs.length ≤ xs.length := by
  induction h with
  | nil => simp
  | per _ _ _ ih => simp only [List.length_cons]; omega
  | skip _ _ ih => simp only [List.length_cons]; omega

theorem folds_length {A cs out : List name.Text} (h : Folds A cs out) :
    out.length ≤ A.length + cs.length := by
  induction h with
  | nil => simp
  | hit _ _ ih => simp only [List.length_cons]; omega
  | miss _ _ ih =>
      simp only [List.length_append, List.length_cons, List.length_nil] at ih ⊢
      omega

/-! ## Result plumbing -/

private theorem bind_ok_elim {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | fail e => cases h
  | exhausted => cases h

/-- A run whose first step continues to `y` leaves a run from `y` with one step fewer. -/
private theorem runs_cont_inv {α β : Type} {body : α → Result (ControlFlow α β)}
    {x y : α} {n : Nat} {r : Result β} (run : Runs body x n r)
    (hy : body x = .ok (.cont y)) : ∃ m, n = m + 1 ∧ Runs body y m r := by
  cases run with
  | done h => rw [hy] at h; cases h
  | fail h => rw [hy] at h; cases h
  | cont h' hrest =>
      have e := hy.symm.trans h'
      have e2 := ControlFlow.cont.inj (Result.ok.inj e)
      subst e2
      exact ⟨_, rfl, hrest⟩

/-! ## `contains` and `push_unique_text` -/

private theorem contains_hit {t x : name.Text} {xs : List name.Text} (hit : x.val = t.val) :
    descriptor.register.contains_loop.body t ⟨x :: xs⟩ = .ok (.done true) := by
  unfold descriptor.register.contains_loop.body
  simp [IteratorSliceIter.next_cons, eq_text, hit]

private theorem contains_miss {t x : name.Text} {xs : List name.Text} (miss : x.val ≠ t.val) :
    descriptor.register.contains_loop.body t ⟨x :: xs⟩ = .ok (.cont ⟨xs⟩) := by
  unfold descriptor.register.contains_loop.body
  simp [IteratorSliceIter.next_cons, eq_text, miss]

private theorem contains_nil (t : name.Text) :
    descriptor.register.contains_loop.body t ⟨([] : List name.Text)⟩ = .ok (.done false) := by
  unfold descriptor.register.contains_loop.body
  simp [IteratorSliceIter.next_nil]

private theorem contains_run : ∀ (xs : List name.Text) (t : name.Text),
    ∃ (n : Nat) (b : Bool), n ≤ xs.length + 1 ∧
      Runs (fun it => descriptor.register.contains_loop.body t it) ⟨xs⟩ n (.ok b) ∧
      (b = true ↔ ∃ x ∈ xs, x.val = t.val)
  | [], t => ⟨1, false, by simp, Runs.done (contains_nil t), by simp⟩
  | x :: xs, t => by
      by_cases hit : x.val = t.val
      · exact ⟨1, true, by simp, Runs.done (contains_hit hit), by simp [hit]⟩
      · obtain ⟨n, b, bound, run, spec⟩ := contains_run xs t
        refine ⟨n + 1, b, by simpa using Nat.succ_le_succ bound,
          Runs.cont (contains_miss hit) run, ?_⟩
        rw [spec]
        constructor
        · rintro ⟨y, hy, hyt⟩
          exact ⟨y, List.mem_cons_of_mem _ hy, hyt⟩
        · rintro ⟨y, hy, hyt⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd hyt hit
          · exact ⟨y, hy', hyt⟩

/-- `contains` reports whether a present name equals the target. -/
theorem contains_gives (s : alloc.vec.Vec name.Text) (t : name.Text) :
    ∃ b, descriptor.register.contains s t = .ok b ∧ (b = true ↔ ∃ x ∈ s.val, x.val = t.val) := by
  obtain ⟨n, b, bound, run, spec⟩ := contains_run s.val t
  refine ⟨b, ?_, spec⟩
  unfold descriptor.register.contains
  have hiter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s =
      .ok ⟨s.val⟩ := rfl
  simp only [hiter, bind_ok]
  exact run.iterate_eq bound

private theorem push_at_end (v : alloc.vec.Vec name.Text) (x : name.Text)
    (room : v.val.length + 1 < UScalarTy.Usize.size) :
    ∃ w, alloc.vec.Vec.push v x = .ok w ∧ w.val = v.val ++ [x] :=
  ⟨⟨v.val ++ [x], by simpa using room⟩, alloc.vec.Vec.push_eq_ok_iff.mpr rfl, rfl⟩

/-- `push_unique_text` pushes the name exactly when no present name equals it. -/
theorem push_unique_gives (out : alloc.vec.Vec name.Text) (t : name.Text)
    (room : out.val.length + 1 < UScalarTy.Usize.size) :
    ∃ b v, descriptor.register.push_unique_text out t = .ok (b, v) ∧
      ((∃ x ∈ out.val, x.val = t.val) → b = false ∧ v.val = out.val) ∧
      ((¬ ∃ x ∈ out.val, x.val = t.val) → b = true ∧ v.val = out.val ++ [t]) := by
  obtain ⟨c, hc, iff⟩ := contains_gives out t
  by_cases hm : ∃ x ∈ out.val, x.val = t.val
  · have hc' : c = true := iff.mpr hm
    refine ⟨false, out, ?_, fun _ => ⟨rfl, rfl⟩, fun h => absurd hm h⟩
    unfold descriptor.register.push_unique_text
    simp [hc, hc']
  · have hc' : c = false := by
      cases c
      · rfl
      · exact absurd (iff.mp rfl) hm
    obtain ⟨w, pw, wv⟩ := push_at_end out t room
    refine ⟨true, w, ?_, fun h => absurd h hm, fun _ => ⟨rfl, wv⟩⟩
    unfold descriptor.register.push_unique_text
    simp [hc, hc', textClone, pw]

/-! ## The loop over the requirements -/

private theorem body_skip {r : descriptor.Requirement} {rest : List descriptor.Requirement}
    {acc : alloc.vec.Vec name.Text} (hp : r.binding.per_item = false) :
    descriptor.register.item_containers_loop.body ⟨r :: rest⟩ acc =
      .ok (.cont (⟨rest⟩, acc)) := by
  unfold descriptor.register.item_containers_loop.body
  simp [IteratorSliceIter.next_cons, hp]

private theorem body_per {r : descriptor.Requirement} {rest : List descriptor.Requirement}
    {acc acc1 : alloc.vec.Vec name.Text} {t : name.Text} {b : Bool}
    (hp : r.binding.per_item = true) (ht : descriptor.register.binding_container r.binding = .ok t)
    (hpush : descriptor.register.push_unique_text acc t = .ok (b, acc1)) :
    descriptor.register.item_containers_loop.body ⟨r :: rest⟩ acc =
      .ok (.cont (⟨rest⟩, acc1)) := by
  unfold descriptor.register.item_containers_loop.body
  simp [IteratorSliceIter.next_cons, hp, ht, hpush]

/-- The walk over the requirements: a run ends with containers that follow the demands. -/
theorem runs_iff : ∀ (xs : List descriptor.Requirement),
    ∀ (acc : alloc.vec.Vec name.Text), acc.val.length + xs.length < UScalarTy.Usize.size →
    ∀ (v : alloc.vec.Vec name.Text),
    ((∃ n, n ≤ xs.length + 1 ∧
        Runs (fun p => descriptor.register.item_containers_loop.body p.1 p.2)
          (⟨xs⟩, acc) n (.ok v))
      ↔ ∃ cs, Wanted xs cs ∧ Folds acc.val cs v.val)
  | [] => by
      intro acc _ v
      have hb : descriptor.register.item_containers_loop.body
          (⟨([] : List descriptor.Requirement)⟩ : core.slice.iter.Iter descriptor.Requirement) acc
          = .ok (.done acc) := by
        unfold descriptor.register.item_containers_loop.body
        simp [IteratorSliceIter.next_nil]
      constructor
      · rintro ⟨n, _, run⟩
        cases run with
        | done h =>
            have e2 := ControlFlow.done.inj (Result.ok.inj (hb.symm.trans h))
            exact ⟨[], Wanted.nil, folds_nil_iff.mpr (congrArg Slice.val e2.symm)⟩
        | cont h _ => exact absurd (hb.symm.trans h) (by simp)
      · rintro ⟨cs, hw, hf⟩
        cases hw
        have hv : v.val = acc.val := folds_nil_iff.mp hf
        have hav : acc = v := Slice.val_inj hv.symm
        subst hav
        exact ⟨1, by simp, Runs.done hb⟩
  | r :: rest => by
      intro acc room v
      have ih := runs_iff rest
      constructor
      · rintro ⟨n, hn, run⟩
        cases hp : r.binding.per_item with
        | false =>
            obtain ⟨m, rfl, hrest⟩ := runs_cont_inv run (body_skip (acc := acc) hp)
            have hm : m ≤ rest.length + 1 := by simp only [List.length_cons] at hn; omega
            obtain ⟨cs, hw, hf⟩ := (ih acc (by simp only [List.length_cons] at room; omega) v).mp
              ⟨m, hm, hrest⟩
            exact ⟨cs, Wanted.skip hp hw, hf⟩
        | true =>
            obtain ⟨t, ht⟩ := binding_container_total r.binding
            have hnt : Names r.binding t.val := (binding_container_iff r.binding t).mp ht
            obtain ⟨b, acc1, hpush, hhit, hmiss⟩ :=
              push_unique_gives acc t (by simp only [List.length_cons] at room; omega)
            obtain ⟨m, rfl, hrest⟩ := runs_cont_inv run (body_per hp ht hpush)
            have hm : m ≤ rest.length + 1 := by simp only [List.length_cons] at hn; omega
            by_cases hpres : ∃ x ∈ acc.val, x.val = t.val
            · obtain ⟨_, hv⟩ := hhit hpres
              have hroom : acc1.val.length + rest.length < UScalarTy.Usize.size := by
                simp only [List.length_cons] at room
                rw [hv]
                omega
              obtain ⟨cs, hw, hf⟩ := (ih acc1 hroom v).mp ⟨m, hm, hrest⟩
              refine ⟨t :: cs, Wanted.per hp hnt hw, Folds.hit hpres ?_⟩
              rw [hv] at hf
              exact hf
            · obtain ⟨_, hv⟩ := hmiss hpres
              have hroom : acc1.val.length + rest.length < UScalarTy.Usize.size := by
                simp only [List.length_cons] at room
                rw [hv]
                simp only [List.length_append, List.length_cons, List.length_nil]
                omega
              obtain ⟨cs, hw, hf⟩ := (ih acc1 hroom v).mp ⟨m, hm, hrest⟩
              refine ⟨t :: cs, Wanted.per hp hnt hw, Folds.miss hpres ?_⟩
              rw [hv] at hf
              exact hf
      · rintro ⟨cs, hw, hf⟩
        cases hw with
        | @per _ _ cs' c hp hn hw' =>
            obtain ⟨t, ht⟩ := binding_container_total r.binding
            have hnt : Names r.binding t.val := (binding_container_iff r.binding t).mp ht
            have htc : t.val = c.val := names_unique hnt hn
            have htc' : t = c := Slice.val_inj htc
            subst htc'
            obtain ⟨b, acc1, hpush, hhit, hmiss⟩ :=
              push_unique_gives acc t (by simp only [List.length_cons] at room; omega)
            have hb := body_per (rest := rest) (acc := acc) hp ht hpush
            rcases folds_cons_iff.mp hf with ⟨hpc, hf'⟩ | ⟨hpc, hf'⟩
            · have hpres : ∃ x ∈ acc.val, x.val = t.val := by
                obtain ⟨x, hx, hxc⟩ := hpc
                exact ⟨x, hx, hxc.trans htc.symm⟩
              obtain ⟨_, hv⟩ := hhit hpres
              have hroom : acc1.val.length + rest.length < UScalarTy.Usize.size := by
                simp only [List.length_cons] at room
                rw [hv]
                omega
              obtain ⟨m, hm, hrest⟩ := (ih acc1 hroom v).mpr ⟨cs', hw', by rw [hv]; exact hf'⟩
              exact ⟨m + 1, by simp only [List.length_cons]; omega, Runs.cont hb hrest⟩
            · have hab : ¬ ∃ x ∈ acc.val, x.val = t.val := fun ⟨x, hx, hxt⟩ =>
                hpc ⟨x, hx, hxt.trans htc⟩
              obtain ⟨_, hv⟩ := hmiss hab
              have hroom : acc1.val.length + rest.length < UScalarTy.Usize.size := by
                simp only [List.length_cons] at room
                rw [hv]
                simp only [List.length_append, List.length_cons, List.length_nil]
                omega
              obtain ⟨m, hm, hrest⟩ := (ih acc1 hroom v).mpr ⟨cs', hw', by rw [hv]; exact hf'⟩
              exact ⟨m + 1, by simp only [List.length_cons]; omega, Runs.cont hb hrest⟩
        | skip hp hw' =>
            have hb := body_skip (rest := rest) (acc := acc) hp
            obtain ⟨m, hm, hrest⟩ := (ih acc (by simp only [List.length_cons] at room; omega) v).mpr
              ⟨cs, hw', hf⟩
            exact ⟨m + 1, by simp only [List.length_cons]; omega, Runs.cont hb hrest⟩

/-! ## The loop as a result, the address step, and `item_containers` -/

/-- The loop returns exactly the containers that the requirements demand. -/
theorem item_loop_iff (xs : List descriptor.Requirement) (acc : alloc.vec.Vec name.Text)
    (room : acc.val.length + xs.length < UScalarTy.Usize.size) (v : alloc.vec.Vec name.Text) :
    descriptor.register.item_containers_loop ⟨xs⟩ acc = .ok v ↔
      ∃ cs, Wanted xs cs ∧ Folds acc.val cs v.val := by
  unfold descriptor.register.item_containers_loop Aeneas.Bounded.loop
  constructor
  · intro h
    obtain ⟨n, hn, run⟩ := iterate_sound h (by intro e; cases e)
    exact (runs_iff xs acc room v).mp ⟨n, hn, run⟩
  · intro h
    obtain ⟨n, hn, run⟩ := (runs_iff xs acc room v).mpr h
    exact run.iterate_eq hn

/-- The address step: an address that is per-item adds its container; any other address adds
nothing. -/
theorem addr_iff (a : Option descriptor.Address) (mid v : alloc.vec.Vec name.Text)
    (room : mid.val.length + 1 < UScalarTy.Usize.size) :
    (match a with
      | none => Result.ok mid
      | some address =>
          if address.binding.per_item then
            (do
              let t ← descriptor.register.binding_container address.binding
              let (_, containers1) ← descriptor.register.push_unique_text mid t
              Result.ok containers1)
          else Result.ok mid) = Result.ok v ↔
      ∃ ac, AddrWanted a ac ∧ Folds mid.val ac v.val := by
  cases a with
  | none =>
      constructor
      · intro h
        have hmv : mid = v := Result.ok.inj h
        exact ⟨[], rfl, folds_nil_iff.mpr (by rw [hmv])⟩
      · rintro ⟨ac, hA, hf⟩
        have hac : ac = [] := hA
        subst hac
        exact congrArg Result.ok (Slice.val_inj (folds_nil_iff.mp hf).symm)
  | some ad =>
      by_cases hp : ad.binding.per_item = true
      · simp only [hp, ↓reduceIte]
        constructor
        · intro h
          obtain ⟨t, ht, h1⟩ := bind_ok_elim h
          obtain ⟨⟨b1, c1⟩, hpush, h2⟩ := bind_ok_elim h1
          have hcv : c1 = v := Result.ok.inj h2
          have hnt : Names ad.binding t.val := (binding_container_iff ad.binding t).mp ht
          obtain ⟨b', acc', hpush', hhit, hmiss⟩ := push_unique_gives mid t room
          have hacc : acc' = c1 := congrArg Prod.snd (Result.ok.inj (hpush'.symm.trans hpush))
          by_cases hpres : ∃ x ∈ mid.val, x.val = t.val
          · obtain ⟨_, hv⟩ := hhit hpres
            have hvm : v.val = mid.val := by rw [← hcv, ← hacc]; exact hv
            exact ⟨[t], Or.inl ⟨hp, t, hnt, rfl⟩, Folds.hit hpres (folds_nil_iff.mpr hvm)⟩
          · obtain ⟨_, hv⟩ := hmiss hpres
            have hvm : v.val = mid.val ++ [t] := by rw [← hcv, ← hacc]; exact hv
            exact ⟨[t], Or.inl ⟨hp, t, hnt, rfl⟩, Folds.miss hpres (folds_nil_iff.mpr hvm)⟩
        · rintro ⟨ac, hA, hf⟩
          rcases hA with ⟨_, c, hn, rfl⟩ | ⟨hp', _⟩
          · obtain ⟨t, ht⟩ := binding_container_total ad.binding
            have hnt : Names ad.binding t.val := (binding_container_iff ad.binding t).mp ht
            have htc : t.val = c.val := names_unique hnt hn
            have htc' : t = c := Slice.val_inj htc
            obtain ⟨b', acc', hpush', hhit, hmiss⟩ := push_unique_gives mid t room
            rw [ht, bind_ok, hpush', bind_ok]
            show Result.ok acc' = Result.ok v
            rcases folds_cons_iff.mp hf with ⟨hpc, hf'⟩ | ⟨hpc, hf'⟩
            · have hpres : ∃ x ∈ mid.val, x.val = t.val := by
                obtain ⟨x, hx, hxc⟩ := hpc
                exact ⟨x, hx, hxc.trans htc.symm⟩
              obtain ⟨_, hv⟩ := hhit hpres
              have hv' : v.val = mid.val := folds_nil_iff.mp hf'
              exact congrArg Result.ok (Slice.val_inj (hv.trans hv'.symm))
            · have hab : ¬ ∃ x ∈ mid.val, x.val = t.val := fun ⟨x, hx, hxt⟩ =>
                hpc ⟨x, hx, hxt.trans htc⟩
              obtain ⟨_, hv⟩ := hmiss hab
              have hv' : v.val = mid.val ++ [c] := folds_nil_iff.mp hf'
              exact congrArg Result.ok (Slice.val_inj (by rw [hv, hv', htc']))
          · exact absurd (hp'.symm.trans hp) Bool.false_ne_true
      · simp only [hp]
        have hp' : ad.binding.per_item = false := by simpa using hp
        constructor
        · intro h
          have hmv : mid = v := Result.ok.inj h
          exact ⟨[], Or.inr ⟨hp', rfl⟩, folds_nil_iff.mpr (by rw [hmv])⟩
        · rintro ⟨ac, hA, hf⟩
          rcases hA with ⟨hq, _⟩ | ⟨_, rfl⟩
          · exact absurd hq hp
          · exact congrArg Result.ok (Slice.val_inj (folds_nil_iff.mp hf).symm)

/-- `item_containers` returns exactly the containers that its requirements and address demand,
given that the requirement list leaves room for the walk. -/
theorem item_containers_iff (m : descriptor.Method) (v : alloc.vec.Vec name.Text)
    (room : m.requirements.val.length + 1 < UScalarTy.Usize.size) :
    descriptor.register.item_containers m = .ok v ↔
      ∃ (rc ac : List name.Text) (mid : alloc.vec.Vec name.Text),
        Wanted m.requirements.val rc ∧ AddrWanted m.address ac ∧
        Folds [] rc mid.val ∧ Folds mid.val ac v.val := by
  have hi : core.slice.Slice.iter (alloc.vec.Vec.deref m.requirements) =
      .ok ⟨m.requirements.val⟩ := rfl
  have hnew : (alloc.vec.Vec.new name.Text).val = [] := rfl
  have hroom0 : (alloc.vec.Vec.new name.Text).val.length + m.requirements.val.length <
      UScalarTy.Usize.size := by
    rw [hnew]
    simp only [List.length_nil, Nat.zero_add]
    omega
  unfold descriptor.register.item_containers
  dsimp only
  rw [hi, bind_ok]
  constructor
  · intro h
    obtain ⟨mid, hl, h2⟩ := bind_ok_elim h
    obtain ⟨rc, hw, hf⟩ :=
      (item_loop_iff m.requirements.val (alloc.vec.Vec.new name.Text) hroom0 mid).mp hl
    have h1 : mid.val.length ≤ rc.length := by
      have := folds_length hf
      rw [hnew] at this
      simpa using this
    have hlen : mid.val.length + 1 < UScalarTy.Usize.size := by
      have := wanted_length hw
      omega
    obtain ⟨ac, hA, hf2⟩ := (addr_iff m.address mid v hlen).mp h2
    exact ⟨rc, ac, mid, hw, hA, hf, hf2⟩
  · rintro ⟨rc, ac, mid, hw, hA, hf, hf2⟩
    have hl := (item_loop_iff m.requirements.val (alloc.vec.Vec.new name.Text) hroom0 mid).mpr
      ⟨rc, hw, hf⟩
    have hlen : mid.val.length + 1 < UScalarTy.Usize.size := by
      have h1 := folds_length hf
      have h2 := wanted_length hw
      simp only [List.length_nil, Nat.zero_add] at h1
      omega
    rw [hl, bind_ok]
    exact (addr_iff m.address mid v hlen).mpr ⟨ac, hA, hf2⟩

#print axioms item_containers_iff

end AuthzProof.ItemContainers
