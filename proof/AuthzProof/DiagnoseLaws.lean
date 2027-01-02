module
public import AuthzProof.Chain
public import AuthzProof.CatalogMethodInputs
public import AuthzProof.ResourceSize

/-! §4.2. **`Catalog::diagnose`** agrees with `Catalog::interpret_with` on every accepted
    descriptor set and always emits at least one diagnostic on every refusal. -/

@[expose] public section
open Aeneas.Bounded authz
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.DiagnoseLaws
open SchemaRules Gives DescriptorSize
open FromDescriptors (Installation Interpreted)

private theorem iterate_mono {σ α : Type} {f : σ → Result (ControlFlow σ α)} {n m : Nat} {s : σ} {y : α}
    (h : iterate f n s = .ok y) (le : n ≤ m) : iterate f m s = .ok y := by
  induction n generalizing m s with
  | zero => cases h
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [iterate] at h ⊢
    cases hf : f s with
    | fail e => rw [hf] at h; cases h
    | exhausted => rw [hf] at h; cases h
    | ok cf =>
      rw [hf] at h
      cases cf with
      | done a => simpa using h
      | cont s' => exact ih (by simpa using h) (by omega)

/-! ## Basic helpers: `Place`, `add`, `mentions`, `everywhere` -/

private theorem place_clone (p : descriptor.register.diagnose.Place) :
    descriptor.register.diagnose.Place.Insts.CoreCloneClone.clone p = .ok p := by
  unfold descriptor.register.diagnose.Place.Insts.CoreCloneClone.clone
  rw [textClone, bind_ok, alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun _ _ => rfl), bind_ok]

private theorem bind_ok_iff {α β : Type} {x : Result α} {f : α → Result β} {y : β} :
    (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | ok a => simp
  | fail _ => simp
  | exhausted => simp

private theorem mem_le_sum : ∀ {xs : List Nat} {x : Nat}, x ∈ xs → x ≤ xs.sum
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := mem_le_sum h; simp; omega

private theorem place_eq_total (a b : descriptor.register.diagnose.Place) :
    ∃ r, descriptor.register.diagnose.Place.Insts.CoreCmpPartialEqPlace.eq a b = .ok r := by
  unfold descriptor.register.diagnose.Place.Insts.CoreCmpPartialEqPlace.eq
  rw [ne_default a.file b.file, bind_ok]
  by_cases hne : decide (a.file ≠ b.file) = true
  · rw [ite_eq_left hne]; exact ⟨false, rfl⟩
  · rw [ite_eq_right hne]
    by_cases hlen : alloc.vec.Vec.len a.path = alloc.vec.Vec.len b.path
    · simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hlen' : a.path.val.length = b.path.val.length := by simpa using congrArg UScalar.val hlen
      suffices aux : ∀ (n : Nat) (i : Std.Usize), i.val + n = UScalarTy.Usize.size →
          ∃ r, iterate (descriptor.register.diagnose.Place.Insts.CoreCmpPartialEqPlace.eq_loop.body a.path b.path) n i = .ok r by
        exact aux UScalarTy.Usize.size ⟨0, by decide⟩ (by simp)
      intro n
      induction n with
      | zero => intro i h; have := i.bound; omega
      | succ n ih =>
        intro i budget
        rw [iterate]
        unfold descriptor.register.diagnose.Place.Insts.CoreCmpPartialEqPlace.eq_loop.body
        by_cases lt : i.val < a.path.val.length
        · have lt' : i.val < b.path.val.length := by omega
          let j : Std.Usize := ⟨i.val + 1, by have := a.path.bound; omega⟩
          simp only [show i < alloc.vec.Vec.len a.path from ShapeBound.below.mpr lt, ↓reduceIte,
            index_known (List.getElem?_eq_getElem lt), index_known (List.getElem?_eq_getElem lt'), bind_ok]
          by_cases eq : a.path.val[i.val] = b.path.val[i.val]
          · simp only [eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, advance_known i j rfl, bind_ok]
            exact ih j (by dsimp [j]; omega)
          · simp only [bne_iff_ne.mpr eq, ↓reduceIte]
            exact ⟨false, rfl⟩
        · simp only [show ¬ i < alloc.vec.Vec.len a.path from mt ShapeBound.below.mp lt, ↓reduceIte]
          exact ⟨true, rfl⟩
    · simp only [bne_iff_ne.mpr hlen, ↓reduceIte]
      exact ⟨false, rfl⟩

private theorem nowhere_ok : ∃ p, descriptor.register.diagnose.nowhere = .ok p :=
  ⟨⟨Str.ofBytes [], alloc.vec.Vec.new _⟩, rfl⟩

private theorem add_total (found : Vec descriptor.register.diagnose.Diagnostic)
    (error : descriptor.RegistrationError) (place : descriptor.register.diagnose.Place)
    (cap : found.val.length ≤ 1000) :
    ∃ out, descriptor.register.diagnose.add found error place = .ok out ∧
      out.val.length ≤ 1000 ∧ out.val ≠ [] ∧ found.val.length ≤ out.val.length := by
  unfold descriptor.register.diagnose.add descriptor.register.diagnose.is_full descriptor.register.diagnose.MAX_DIAGNOSTICS
  simp only [alloc.vec.Vec.deref_eq, bind_ok]
  by_cases full : Slice.len found ≥ (⟨1000, by decide⟩ : Std.Usize)
  · have hge : 1000 ≤ found.val.length := by
      have h : 1000 ≤ (Slice.len found).val := full
      rwa [Slice.len_val] at h
    exact ⟨found, by simp only [full, decide_true, ↓reduceIte], cap, fun h => by rw [h] at hge; simp at hge, Nat.le_refl _⟩
  · have hlt : found.val.length < 1000 := by
      have h : ¬ 1000 ≤ (Slice.len found).val := full
      rw [Slice.len_val] at h; omega
    have room : found.val.length + 1 < UScalarTy.Usize.size := by
      have : 1001 < UScalarTy.Usize.size := by decide
      omega
    simp only [full, decide_false, Bool.false_eq_true, ↓reduceIte, core.slice.iter.iter_eq_ok, bind_ok]
    suffices aux : ∀ (xs : List descriptor.register.diagnose.Diagnostic),
        (xs ≠ [] → found.val ≠ []) →
        ∃ out, descriptor.register.diagnose.add_loop ⟨xs⟩ found error place = .ok out ∧
          out.val.length ≤ 1000 ∧ out.val ≠ [] ∧ found.val.length ≤ out.val.length by
      exact aux found.val id
    intro xs
    induction xs with
    | nil =>
      intro _
      have hp : alloc.vec.Vec.push found ⟨error, place⟩ = .ok ⟨found.val ++ [⟨error, place⟩], by simp; omega⟩ :=
        alloc.vec.Vec.push_of_lt found ⟨error, place⟩ room
      refine ⟨⟨found.val ++ [⟨error, place⟩], by simp; omega⟩, ?_, by simp; omega, by simp, by simp⟩
      change iterate (fun iter1 => descriptor.register.diagnose.add_loop.body found error place iter1) 1 ⟨[]⟩ = _
      rw [iterate]
      simp [descriptor.register.diagnose.add_loop.body, hp]
    | cons d ds ih =>
      intro hne
      have hfne : found.val ≠ [] := hne (List.cons_ne_nil _ _)
      change ∃ out, iterate (fun iter1 => descriptor.register.diagnose.add_loop.body found error place iter1)
          (ds.length + 1 + 1) ⟨d :: ds⟩ = .ok out ∧ _
      rw [iterate]
      unfold descriptor.register.diagnose.add_loop.body
      simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
      unfold descriptor.RegistrationError.Insts.CoreCmpPartialEqRegistrationError.eq
      rw [bind_ok]
      by_cases hre : d.error.read_discriminant = error.read_discriminant
      · rw [ite_eq_left (decide_eq_true hre)]
        obtain ⟨b1, hb1⟩ := place_eq_total d.place place
        rw [hb1, bind_ok]
        cases b1 with
        | true => exact ⟨found, rfl, cap, hfne, Nat.le_refl _⟩
        | false => exact ih (fun _ => hfne)
      · rw [ite_eq_right (by rw [decide_eq_false hre]; decide)]
        exact ih (fun _ => hfne)

private theorem mentions_total (found : Slice descriptor.register.diagnose.Diagnostic)
    (error : descriptor.RegistrationError) :
    ∃ b, descriptor.register.diagnose.mentions found error = .ok b ∧ (b = true → found.val ≠ []) := by
  unfold descriptor.register.diagnose.mentions
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  suffices aux : ∀ (xs : List descriptor.register.diagnose.Diagnostic),
      ∃ b, descriptor.register.diagnose.mentions_loop ⟨xs⟩ error = .ok b ∧ (b = true → xs ≠ []) by
    exact aux found.val
  intro xs
  induction xs with
  | nil => exact ⟨false, rfl, by simp⟩
  | cons d ds ih =>
    change ∃ b, iterate (fun iter1 => descriptor.register.diagnose.mentions_loop.body error iter1)
        (ds.length + 1 + 1) ⟨d :: ds⟩ = .ok b ∧ _
    rw [iterate]
    unfold descriptor.register.diagnose.mentions_loop.body
    simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
    unfold descriptor.RegistrationError.Insts.CoreCmpPartialEqRegistrationError.eq
    rw [bind_ok]
    by_cases hre : d.error.read_discriminant = error.read_discriminant
    · exact ⟨true, by rw [ite_eq_left (decide_eq_true hre)], fun _ => List.cons_ne_nil _ _⟩
    · rw [ite_eq_right (by rw [decide_eq_false hre]; decide)]
      obtain ⟨b, run, _⟩ := ih
      exact ⟨b, run, fun _ => List.cons_ne_nil _ _⟩

private theorem everywhere_total (error : descriptor.RegistrationError) :
    ∃ ds, descriptor.register.diagnose.everywhere error = .ok ds ∧ ds.val ≠ [] := by
  unfold descriptor.register.diagnose.everywhere
  obtain ⟨p, hp⟩ := nowhere_ok
  obtain ⟨ds, hds, _, hne, _⟩ := add_total (alloc.vec.Vec.new _) error p (by simp)
  exact ⟨ds, by rw [hp, bind_ok, hds], hne⟩

/-! ## Message names from `Declares` are valid UTF-8 -/

private def ValidMessageNames (s : descriptor.schema.Schema) : Prop :=
  ∀ m ∈ s.messages.val, Utf8Valid m.name.bytes.val

private theorem local_name_valid {r name} (h : SchemaRules.Local r (.Ok name)) :
    Utf8Valid name.bytes.val := by
  unfold SchemaRules.Local Symbol.LocalMeaning at h
  cases h with
  | @checked original normalized _ read spell check =>
    cases check
    exact (NameParse.str_ext spell) ▸ Record.StringMeaning.valid read

private theorem qualified_name_valid {a b out : Str}
    (ha : Utf8Valid a.bytes.val) (hb : Utf8Valid b.bytes.val)
    (hq : SchemaDecodeExact.Qualified a b out) : Utf8Valid out.bytes.val := by
  rcases hq with ⟨_, rfl⟩ | ⟨_, eq⟩
  · exact hb
  · rw [eq]
    have dot : Utf8Valid ((⟨46, by decide⟩ : Std.U8) :: b.bytes.val) :=
      .cons (unit := [⟨46, by decide⟩]) (.ascii (by decide)) hb
    exact Text.concatenate ha dot

private theorem enums_msg_names {p b r t s s'} (h : Enums p b r t s (.Ok s'))
    (safe : ValidMessageNames s) : ValidMessageNames s' := by
  obtain ⟨_, _, h⟩ := Then.ok h
  refine Goes.keeps (fun _ => ValidMessageNames) (fun _ _ _ _ inv h => ?_) safe h
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, _, _, eq⟩ := Then.ok h
  cases eq; exact inv

private theorem extensions_msg_names {file parent b p r t s s'}
    (h : Extensions file parent b p r t s (.Ok s'))
    (safe : ValidMessageNames s) : ValidMessageNames s' := by
  obtain ⟨_, _, h⟩ := Then.ok h
  refine Goes.keeps (fun _ => ValidMessageNames) (fun _ _ _ _ inv h => ?_) safe h
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, _, _, eq⟩ := Then.ok h
  cases eq; exact inv

private theorem services_msg_names {file p r s s'} (h : Services file p r s (.Ok s'))
    (safe : ValidMessageNames s) : ValidMessageNames s' := by
  obtain ⟨_, _, h⟩ := Then.ok h
  refine Goes.keeps (fun _ => ValidMessageNames) (fun _ _ _ _ inv h => ?_) safe h
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, _, _, eq⟩ := Then.ok h
  cases eq; exact inv

private theorem level_msg_names {file b p depth s ds s' w}
    (h : Level file b p depth s ds (.Ok (s', w)))
    (hp : ∀ d ∈ ds, Utf8Valid d.parent.bytes.val) (safe : ValidMessageNames s) :
    ValidMessageNames s' ∧ ∀ d ∈ w.val, Utf8Valid d.parent.bytes.val := by
  suffices aux : ∀ (xs : List Declaration) (st : descriptor.schema.Schema × Vec Declaration),
      (∀ d ∈ xs, Utf8Valid d.parent.bytes.val) →
      ValidMessageNames st.1 → (∀ d ∈ st.2.val, Utf8Valid d.parent.bytes.val) →
      Goes (MessageDecl file b p depth) Ok st xs (.Ok (s', w)) →
      ValidMessageNames s' ∧ ∀ d ∈ w.val, Utf8Valid d.parent.bytes.val by
    exact aux ds (s, alloc.vec.Vec.new _) hp safe (by simp) h
  intro xs
  induction xs with
  | nil =>
    intro st _ hS hW g
    cases g with | nil eq => cases eq; exact ⟨hS, hW⟩
  | cons d xs ih =>
    intro st hxs hS hW g
    cases g with
    | on step rest =>
      have hd : Utf8Valid d.parent.bytes.val := hxs d List.mem_cons_self
      rcases step with ⟨_, bad⟩ | ⟨_, step⟩
      · cases bad
      obtain ⟨short, hloc, full, hqual, step⟩ := Then.ok step
      have hfull : Utf8Valid full.bytes.val := qualified_name_valid hd (local_name_valid hloc) hqual
      obtain ⟨_, _, step⟩ := Then.ok step
      obtain ⟨_, _, step⟩ := Then.ok step
      obtain ⟨_, _, step⟩ := Then.ok step
      obtain ⟨waiting, hnest, step⟩ := Then.ok step
      obtain ⟨_, _, _, hw', eqw⟩ := Then.ok hnest
      cases eqw
      obtain ⟨_, enums, step⟩ := Then.ok step
      obtain ⟨_, extensions, _, hw, eq⟩ := Then.ok step
      cases eq
      refine ih _ (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) ?_ ?_ rest
      · intro m mem
        dsimp only at mem; rw [hw] at mem
        rcases List.mem_append.mp mem with old | last
        · exact extensions_msg_names extensions (enums_msg_names enums hS) m old
        · cases List.mem_singleton.mp last; exact hfull
      · intro x mem
        dsimp only at mem; rw [hw'] at mem
        rcases List.mem_append.mp mem with old | last
        · exact hW x old
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp last; exact hfull

private theorem levels_msg_names {file b p depth s ds o} (h : Levels file b p depth s ds o)
    (hp : ∀ d ∈ ds, Utf8Valid d.parent.bytes.val) (safe : ValidMessageNames s) :
    ∀ s', o = .Ok s' → ValidMessageNames s' := by
  induction h with
  | nil => intro _ eq; cases eq; exact safe
  | err => intro _ eq; cases eq
  | next h1 _ ih =>
    intro s' eq
    have ⟨hS, hW⟩ := level_msg_names h1 hp safe
    exact ih hW hS s' eq

private theorem file_msg_names {s bytes s'} (h : FileDecl s bytes (.Ok s'))
    (safe : ValidMessageNames s) : ValidMessageNames s' := by
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨f, hf, h⟩ := Then.ok h
  have hpkgValid : Utf8Valid f.package.bytes.val := by
    cases hf with
    | success _ m2 _ _ _ _ _ _ => exact Record.StringMeaning.valid m2
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, _, _, eq⟩ := Then.ok h
    cases eq; exact safe
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, types, h⟩ := Then.ok h
  obtain ⟨_, services, _, _, eq⟩ := Then.ok h
  cases eq
  obtain ⟨_, enums, types⟩ := Then.ok types
  obtain ⟨_, extensions, types⟩ := Then.ok types
  obtain ⟨ds, hnest, levels⟩ := Then.ok types
  obtain ⟨_, _, _, hds, eqds⟩ := Then.ok hnest
  cases eqds
  have hp : ∀ d ∈ ds.val, Utf8Valid d.parent.bytes.val := by
    intro d hd; rw [hds] at hd; simp at hd
    obtain ⟨_, _, rfl⟩ := hd; exact hpkgValid
  exact fun m hm => services_msg_names services
    (levels_msg_names levels hp (extensions_msg_names extensions (enums_msg_names enums safe)) _ rfl) m hm

private theorem declares_msg_names {bytes tags raw} (h : Declares bytes tags (.Ok raw)) :
    ValidMessageNames raw := by
  obtain ⟨set, _, h⟩ := Then.ok h
  suffices aux : ∀ (fs : List wire.Field) (s : descriptor.schema.Schema),
      ValidMessageNames s → Goes SetField Settle s fs (.Ok raw) → ValidMessageNames raw by
    exact aux set.fields.val (blank tags) (by simp [ValidMessageNames, blank]) h
  intro fs
  induction fs with
  | nil =>
    intro s safe g
    cases g with
    | nil hs =>
      obtain ⟨_, _, _, eq⟩ := settle_ok hs
      cases eq; exact safe
  | cons f fs ih =>
    intro s safe g
    cases g with
    | on step rest =>
      cases hv : f.value <;> rw [SetField, hv] at step
      · cases step; exact ih _ safe rest
      · cases step; exact ih _ safe rest
      · rcases step with ⟨_, hfile⟩ | ⟨_, eq⟩
        · exact ih _ (file_msg_names hfile safe) rest
        · cases eq; exact ih _ safe rest
      · cases step; exact ih _ safe rest
      · cases step; exact ih _ safe rest
      · cases step; exact ih _ safe rest

/-! ## Places and source locations -/

private theorem parent_total (name : Str) (valid : Utf8Valid name.bytes.val)
    (short : 2 * name.bytes.val.length < UScalarTy.Usize.size) :
    ∃ p, descriptor.register.diagnose.parent name = .ok p := by
  unfold descriptor.register.diagnose.parent
  simp only [core.str.Str.as_bytes, bind_ok]
  suffices aux : ∀ (k : Nat) (i : Std.Usize), i.val = k → k ≤ name.bytes.val.length →
      ∃ p, iterate (descriptor.register.diagnose.parent_loop.body name name.bytes) (k + 1) i = .ok p by
    obtain ⟨p, hp⟩ := aux name.bytes.val.length (Slice.len name.bytes) (Slice.len_val _) (Nat.le_refl _)
    have le : name.bytes.val.length + 1 ≤ LoopBound.steps (Slice.len name.bytes) := by
      change name.bytes.val.length + 1 ≤ UScalarTy.Usize.size - (Slice.len name.bytes).val
      rw [Slice.len_val]; omega
    exact ⟨p, iterate_mono hp le⟩
  intro k
  induction k with
  | zero =>
    intro i hi _
    rw [iterate]
    unfold descriptor.register.diagnose.parent_loop.body
    have stop : ¬ i > (⟨0, by decide⟩ : Std.Usize) := by change ¬ 0 < i.val; omega
    simp [stop]
  | succ k ih =>
    intro i hi hle
    rw [iterate]
    unfold descriptor.register.diagnose.parent_loop.body
    have pos : i > (⟨0, by decide⟩ : Std.Usize) := by change 0 < i.val; omega
    let i1 : Std.Usize := ⟨k, by have := i.bound; omega⟩
    have hsub : i - (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 := UScalar.sub_eq_ok_iff.mpr (by change k + 1 = i.val; omega)
    have hlt : i1.val < name.bytes.val.length := by dsimp [i1]; omega
    simp only [pos, ↓reduceIte, hsub, bind_ok, Slice.index_usize_of_lt name.bytes i1 hlt]
    by_cases hdot : name.bytes.val[i1.val] = (⟨46, by decide⟩ : Std.U8)
    · have boundary : Utf8Boundary name.bytes.val i1.val :=
        (valid.boundary_iff _).mpr ⟨Nat.le_of_lt hlt, by rw [List.drop_eq_getElem_cons hlt, hdot]; rfl⟩
      have hsplit : ∃ l r, core.str.Str.split_at name i1 = .ok (l, r) :=
        match (core.str.Str.split_spec name i1 valid) with
        | .inl ⟨_, l, r, eq, _, _⟩ => ⟨l, r, eq⟩
        | .inr ⟨no, _⟩ => (no boundary).elim
      obtain ⟨l, r, hsp⟩ := hsplit
      exact ⟨l, by simp [hdot, hsp]⟩
    · simp only [hdot, ↓reduceIte]
      exact ih i1 rfl (by omega)

private theorem zeros_total (count : Std.Usize) :
    ∃ v, descriptor.register.diagnose.zeros count = .ok v ∧ v.val.length = count.val ∧ ∀ x ∈ v.val, x.val = 0 := by
  unfold descriptor.register.diagnose.zeros descriptor.register.diagnose.zeros_loop
  suffices aux : ∀ (rem : Nat) (acc : Vec Std.Usize) (i : Std.Usize),
      i.val ≤ count.val → rem = count.val - i.val → acc.val.length = i.val → (∀ x ∈ acc.val, x.val = 0) →
      ∃ v, iterate (fun (z, i1) => descriptor.register.diagnose.zeros_loop.body count z i1) (rem + 1) (acc, i) = .ok v ∧
        v.val.length = count.val ∧ ∀ x ∈ v.val, x.val = 0 by
    obtain ⟨v, hv, hlen, hz⟩ := aux count.val (alloc.vec.Vec.new _) ⟨0, by decide⟩ (Nat.zero_le _) (by simp) (by simp) (by simp)
    exact ⟨v, iterate_mono hv (by have := count.bound; change count.val + 1 ≤ UScalarTy.Usize.size; omega), hlen, hz⟩
  intro rem
  induction rem with
  | zero =>
    intro acc i hle hrem hlen hz
    rw [iterate]
    unfold descriptor.register.diagnose.zeros_loop.body
    have stop : ¬ i < count := by change ¬ i.val < count.val; omega
    exact ⟨acc, by simp [stop], by omega, hz⟩
  | succ rem ih =>
    intro acc i hle hrem hlen hz
    rw [iterate]
    unfold descriptor.register.diagnose.zeros_loop.body
    have go : i < count := by change i.val < count.val; omega
    have hlt_i : i.val < count.val := by omega
    have room : acc.val.length + 1 < UScalarTy.Usize.size := by have := count.bound; omega
    have hp : alloc.vec.Vec.push acc (⟨0, by decide⟩ : Std.Usize) = .ok ⟨acc.val ++ [⟨0, by decide⟩], by simp; omega⟩ :=
      alloc.vec.Vec.push_of_lt acc _ room
    let i1 : Std.Usize := ⟨i.val + 1, by have := count.bound; omega⟩
    have hinc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 := UScalar.add_eq_ok_iff.mpr rfl
    obtain ⟨v, hv, hlen', hz'⟩ := ih ⟨acc.val ++ [⟨0, by decide⟩], by simp; omega⟩ i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega)
      (by dsimp [i1]; simp; omega) (by intro x hx; simp at hx; rcases hx with hx | rfl; exact hz x hx; rfl)
    refine ⟨v, ?_, hlen', hz'⟩
    simp only [go, ↓reduceIte, hp, bind_ok, hinc]
    exact hv

private theorem next_total (counts : Vec Std.Usize) (index : Std.Usize) (bound : Nat)
    (hlt : index.val < counts.val.length) (hsum : (counts.val.map UScalar.val).sum ≤ bound)
    (hroom : bound + 1 < UScalarTy.Usize.size) :
    ∃ pos counts', descriptor.register.diagnose.next counts index = .ok (pos, counts') ∧
      counts'.val.length = counts.val.length ∧ (counts'.val.map UScalar.val).sum = (counts.val.map UScalar.val).sum + 1 := by
  unfold descriptor.register.diagnose.next
  let pos := counts.val[index.val]
  have hpos_le : pos.val ≤ (counts.val.map UScalar.val).sum := by
    have : pos.val ∈ counts.val.map UScalar.val := List.mem_map.mpr ⟨pos, List.getElem_mem hlt, rfl⟩
    exact mem_le_sum this
  let pos1 : Std.Usize := ⟨pos.val + 1, by omega⟩
  have hadd : pos + (⟨1, by decide⟩ : Std.Usize) = Result.ok pos1 := UScalar.add_eq_ok_iff.mpr rfl
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) counts index = .ok pos :=
    index_known (List.getElem?_eq_getElem hlt)
  have hmut : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize) counts index =
      .ok (pos, Slice.set counts index) := by
    rw [alloc.vec.Vec.index_mut_usize_eq, alloc.vec.Vec.deref_eq]
    exact Slice.index_mut_usize_of_lt counts index hlt
  have hset_val : (Slice.set counts index pos1).val = counts.val.set index.val pos1 :=
    Slice.set_val counts index pos1
  refine ⟨pos, Slice.set counts index pos1, by simp [hidx, hadd, hmut], by rw [hset_val]; simp, ?_⟩
  rw [hset_val]
  have hset : ((counts.val.set index.val pos1).map UScalar.val).sum = (counts.val.map UScalar.val).sum + 1 := by
    rw [List.map_set]
    have hlt' : index.val < (counts.val.map UScalar.val).length := by simp [hlt]
    have hget : (counts.val.map UScalar.val)[index.val] = pos.val := by simp [pos]
    have hsplit := List.take_append_drop index.val (counts.val.map UScalar.val)
    have hdrop : (counts.val.map UScalar.val).drop index.val = pos.val :: (counts.val.map UScalar.val).drop (index.val + 1) := by
      rw [List.drop_eq_getElem_cons hlt', hget]
    have hset_eq : (counts.val.map UScalar.val).set index.val pos1.val =
        (counts.val.map UScalar.val).take index.val ++ (pos.val + 1) :: (counts.val.map UScalar.val).drop (index.val + 1) := by
      rw [List.set_eq_take_append_cons_drop]
      simp only [hlt', ↓reduceIte, pos1]
    rw [hset_eq, List.sum_append_nat, List.sum_cons]
    have hsum_orig : (counts.val.map UScalar.val).sum =
        ((counts.val.map UScalar.val).take index.val).sum + (pos.val + ((counts.val.map UScalar.val).drop (index.val + 1)).sum) := by
      conv_lhs => rw [← hsplit, hdrop, List.sum_append_nat, List.sum_cons]
    omega
  exact hset

private theorem outer_total {s : descriptor.schema.Schema} (linked : Linked s)
    (valid : ValidMessageNames s) (m : Std.Usize) (hlt : m.val < s.messages.val.length) :
    ∃ o, descriptor.register.diagnose.Schema.outer s m = .ok o ∧ ∀ u, o = some u → u.val < m.val := by
  unfold descriptor.register.diagnose.Schema.outer
  let msg := s.messages.val[m.val]
  have hidx := index_known (List.getElem?_eq_getElem hlt)
  have hshort : 2 * msg.name.bytes.val.length < UScalarTy.Usize.size := by
    have hf : msg.name.bytes.val.length ≤ 8589934592 := (linked.placed.messages msg (List.getElem_mem hlt)).2
    have hbig : 2 * 8589934592 < UScalarTy.Usize.size := by decide
    omega
  obtain ⟨par, hpar⟩ := parent_total msg.name (valid msg (List.getElem_mem hlt)) hshort
  obtain ⟨o, ho, _⟩ := NameTables.message_index linked.indexed par
  rw [hidx, bind_ok]
  have hderef : msg.name.deref = .ok msg.name := rfl
  rw [hderef, bind_ok, hpar, bind_ok, ho, bind_ok]
  cases o with
  | none => exact ⟨none, rfl, by simp⟩
  | some u =>
    dsimp only
    by_cases hlt' : u < m
    · have hult : u.val < s.messages.val.length := Nat.lt_trans hlt' hlt
      rw [ite_eq_left hlt', index_known (List.getElem?_eq_getElem hult), bind_ok]
      by_cases hfeq : s.messages.val[u.val].file = msg.file
      · exact ⟨some u, by simp [hfeq, msg], fun _ h => by cases h; exact hlt'⟩
      · exact ⟨none, by simp [hfeq, msg], by simp⟩
    · exact ⟨none, by rw [ite_eq_right hlt'], by simp⟩

private theorem places_of_total {s : descriptor.schema.Schema} (linked : Linked s)
    (valid : ValidMessageNames s) :
    ∃ places, descriptor.register.diagnose.Places.of s = .ok places ∧
      places.messages.val.length = s.messages.val.length ∧
      places.services.val.length = s.services.val.length := by
  have hbig : 1099511627776 + 10 < UScalarTy.Usize.size := by decide
  have hwide_m : s.messages.val.length + 1 < UScalarTy.Usize.size := by have := linked.wide.messages; omega
  have hwide_s : s.services.val.length + 1 < UScalarTy.Usize.size := by have := linked.wide.services; omega
  unfold descriptor.register.diagnose.Places.of
  obtain ⟨top0, htop0, htop0_len, htop0_z⟩ := zeros_total (alloc.vec.Vec.len s.files)
  obtain ⟨nested0, hnest0, hnest0_len, hnest0_z⟩ := zeros_total (alloc.vec.Vec.len s.messages)
  obtain ⟨top1, htop1, htop1_len, htop1_z⟩ := zeros_total (alloc.vec.Vec.len s.files)
  have hsum0 : ∀ xs : List Std.Usize, (∀ x ∈ xs, x.val = 0) → (xs.map UScalar.val).sum = 0 := by
    intro xs; induction xs with
    | nil => intro _; simp
    | cons x xs ih => intro hv; simp [hv x List.mem_cons_self, ih (fun y hy => hv y (List.mem_cons_of_mem _ hy))]
  have hloop0 : ∀ (rem : Nat) (top nested msgs : Vec Std.Usize) (i : Std.Usize),
      i.val ≤ s.messages.val.length → rem = s.messages.val.length - i.val →
      top.val.length = s.files.val.length → nested.val.length = s.messages.val.length →
      msgs.val.length = i.val →
      (top.val.map UScalar.val).sum + (nested.val.map UScalar.val).sum = i.val →
      ∃ out, iterate (fun (t, n, ms, j) => descriptor.register.diagnose.Places.of_loop0.body
          s.extension_package s.tags s.core_client s.files s.messages s.enums s.services s.extensions
          s.file_names s.symbols s.links s.annotators t n ms j) (rem + 1) (top, nested, msgs, i) = .ok out ∧
        out.val.length = s.messages.val.length := by
    intro rem
    induction rem with
    | zero =>
      intro top nested msgs i hle hrem _ _ hmlen _
      rw [iterate]
      unfold descriptor.register.diagnose.Places.of_loop0.body
      have stop : ¬ i < alloc.vec.Vec.len s.messages := mt ShapeBound.below.mp (by omega)
      exact ⟨msgs, by simp [stop], by omega⟩
    | succ rem ih =>
      intro top nested msgs i hle hrem htlen hnlen hmlen hsum
      rw [iterate]
      unfold descriptor.register.diagnose.Places.of_loop0.body
      have hlt : i.val < s.messages.val.length := by omega
      have go : i < alloc.vec.Vec.len s.messages := ShapeBound.below.mpr hlt
      obtain ⟨o, ho, hult⟩ := outer_total linked valid i hlt
      simp only [go, ↓reduceIte, ho, bind_ok]
      let i1 : Std.Usize := ⟨i.val + 1, by omega⟩
      have hinc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 := UScalar.add_eq_ok_iff.mpr rfl
      cases o with
      | none =>
        have hfile : s.messages.val[i.val].file.val < top.val.length := by
          rw [htlen]; exact linked.message_file _ (List.getElem_mem hlt)
        obtain ⟨pos, top', hnext, htlen', htsum⟩ := next_total top s.messages.val[i.val].file s.messages.val.length
          hfile (by omega) hwide_m
        have hpush : alloc.vec.Vec.push msgs pos = .ok ⟨msgs.val ++ [pos], by simp; omega⟩ :=
          alloc.vec.Vec.push_of_lt msgs pos (by omega)
        simp only [index_known (List.getElem?_eq_getElem hlt), bind_ok, hnext, hpush, hinc]
        exact ih top' nested ⟨msgs.val ++ [pos], by simp; omega⟩ i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega)
          (htlen'.trans htlen) hnlen (by dsimp [i1]; simp; omega) (by dsimp [i1]; omega)
      | some u =>
        have hu : u.val < nested.val.length := by rw [hnlen]; exact Nat.lt_trans (hult u rfl) hlt
        obtain ⟨pos, nested', hnext, hnlen', hnsum⟩ := next_total nested u s.messages.val.length
          hu (by omega) hwide_m
        have hpush : alloc.vec.Vec.push msgs pos = .ok ⟨msgs.val ++ [pos], by simp; omega⟩ :=
          alloc.vec.Vec.push_of_lt msgs pos (by omega)
        simp only [hnext, bind_ok, hpush, hinc]
        exact ih top nested' ⟨msgs.val ++ [pos], by simp; omega⟩ i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega)
          htlen (hnlen'.trans hnlen) (by dsimp [i1]; simp; omega) (by dsimp [i1]; omega)
  have hloop1 : ∀ (rem : Nat) (top svcs : Vec Std.Usize) (i : Std.Usize),
      i.val ≤ s.services.val.length → rem = s.services.val.length - i.val →
      top.val.length = s.files.val.length → svcs.val.length = i.val →
      (top.val.map UScalar.val).sum = i.val →
      ∃ out, iterate (fun (t, ss, j) => descriptor.register.diagnose.Places.of_loop1.body s.services t ss j)
          (rem + 1) (top, svcs, i) = .ok out ∧ out.val.length = s.services.val.length := by
    intro rem
    induction rem with
    | zero =>
      intro top svcs i hle hrem _ hslen _
      rw [iterate]
      unfold descriptor.register.diagnose.Places.of_loop1.body
      have stop : ¬ i < alloc.vec.Vec.len s.services := mt ShapeBound.below.mp (by omega)
      exact ⟨svcs, by simp [stop], by omega⟩
    | succ rem ih =>
      intro top svcs i hle hrem htlen hslen hsum
      rw [iterate]
      unfold descriptor.register.diagnose.Places.of_loop1.body
      have hlt : i.val < s.services.val.length := by omega
      have go : i < alloc.vec.Vec.len s.services := ShapeBound.below.mpr hlt
      have hfile : s.services.val[i.val].file.val < top.val.length := by
        rw [htlen]; exact linked.service_file _ (List.getElem_mem hlt)
      obtain ⟨pos, top', hnext, htlen', htsum⟩ := next_total top s.services.val[i.val].file s.services.val.length
        hfile (by omega) hwide_s
      have hpush : alloc.vec.Vec.push svcs pos = .ok ⟨svcs.val ++ [pos], by simp; omega⟩ :=
        alloc.vec.Vec.push_of_lt svcs pos (by omega)
      let i1 : Std.Usize := ⟨i.val + 1, by omega⟩
      have hinc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 := UScalar.add_eq_ok_iff.mpr rfl
      simp only [go, ↓reduceIte, index_known (List.getElem?_eq_getElem hlt), bind_ok, hnext, hpush, hinc]
      exact ih top' ⟨svcs.val ++ [pos], by simp; omega⟩ i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega)
        (htlen'.trans htlen) (by dsimp [i1]; simp; omega) (by dsimp [i1]; omega)
  obtain ⟨msgs, hmsgs, hmlen⟩ := hloop0 s.messages.val.length top0 nested0 (alloc.vec.Vec.new _) ⟨0, by decide⟩
    (Nat.zero_le _) (by simp) (by simpa using htop0_len) (by simpa using hnest0_len) (by simp)
    (by simp [hsum0 top0.val htop0_z, hsum0 nested0.val hnest0_z])
  obtain ⟨svcs, hsvcs, hslen⟩ := hloop1 s.services.val.length top0 (alloc.vec.Vec.new _) ⟨0, by decide⟩
    (Nat.zero_le _) (by simp) (by simpa using htop0_len) (by simp) (by simp [hsum0 top0.val htop0_z])
  refine ⟨⟨msgs, svcs⟩, ?_, hmlen, hslen⟩
  dsimp only
  rw [htop0, bind_ok, hnest0, bind_ok]
  have hm : descriptor.register.diagnose.Places.of_loop0 s.extension_package s.tags s.core_client s.files s.messages
      s.enums s.services s.extensions s.file_names s.symbols s.links s.annotators top0 nested0 (alloc.vec.Vec.new _) ⟨0, by decide⟩ = .ok msgs :=
    iterate_mono hmsgs (by change s.messages.val.length + 1 ≤ UScalarTy.Usize.size; omega)
  have hs : descriptor.register.diagnose.Places.of_loop1 s.services top0 (alloc.vec.Vec.new _) ⟨0, by decide⟩ = .ok svcs :=
    iterate_mono hsvcs (by change s.services.val.length + 1 ≤ UScalarTy.Usize.size; omega)
  rw [hm, bind_ok, bind_ok, hs, bind_ok]

private theorem message_place_total {s : descriptor.schema.Schema} {places : descriptor.register.diagnose.Places}
    (linked : Linked s) (valid : ValidMessageNames s)
    (hpm : places.messages.val.length = s.messages.val.length)
    (m : Std.Usize) (hlt : m.val < s.messages.val.length) :
    ∃ p, descriptor.register.diagnose.Schema.message_place s places m = .ok p ∧
      p.path.val.length ≤ 2 * s.messages.val.length + 2 := by
  have hwide : 4 * s.messages.val.length + 20 < UScalarTy.Usize.size := by
    have : s.messages.val.length ≤ 1099511627776 := linked.wide.messages
    have : 4 * 1099511627776 + 20 < UScalarTy.Usize.size := by decide
    omega
  have hloop0 : ∀ (k : Nat) (at_ : Std.Usize) (steps : Vec Std.I32),
      at_.val ≤ k → at_.val < s.messages.val.length →
      steps.val.length + 2 * at_.val ≤ 2 * s.messages.val.length →
      ∃ out_steps out_at, iterate (fun (a, st) => descriptor.register.diagnose.Schema.message_place_loop0.body s places a st)
          (k + 1) (at_, steps) = .ok (places, out_steps, out_at) ∧
        out_at.val < s.messages.val.length ∧ out_steps.val.length ≤ 2 * s.messages.val.length := by
    intro k
    induction k with
    | zero =>
      intro at_ steps hle hlt' hlen
      rw [iterate]
      dsimp only
      unfold descriptor.register.diagnose.Schema.message_place_loop0.body
      obtain ⟨o, ho, hult⟩ := outer_total linked valid at_ hlt'
      cases o with
      | none => exact ⟨steps, at_, by simp [ho], hlt', by omega⟩
      | some u => have := hult u rfl; omega
    | succ k ih =>
      intro at_ steps hle hlt' hlen
      rw [iterate]
      dsimp only
      unfold descriptor.register.diagnose.Schema.message_place_loop0.body
      obtain ⟨o, ho, hult⟩ := outer_total linked valid at_ hlt'
      cases o with
      | none => exact ⟨steps, at_, by simp [ho], hlt', by omega⟩
      | some u =>
        have hu : u.val < at_.val := hult u rfl
        have hpm_lt : at_.val < places.messages.val.length := by omega
        have hp1 : alloc.vec.Vec.push steps (UScalar.hcast .I32 places.messages.val[at_.val]) =
            .ok ⟨steps.val ++ [UScalar.hcast .I32 places.messages.val[at_.val]], by simp; omega⟩ :=
          alloc.vec.Vec.push_of_lt steps _ (by omega)
        let s1 : Vec Std.I32 := ⟨steps.val ++ [UScalar.hcast .I32 places.messages.val[at_.val]], by simp; omega⟩
        have hp2 : alloc.vec.Vec.push s1 descriptor.register.diagnose.NESTED =
            .ok ⟨s1.val ++ [descriptor.register.diagnose.NESTED], by simp [s1]; omega⟩ :=
          alloc.vec.Vec.push_of_lt s1 _ (by simp [s1]; omega)
        rw [ho, bind_ok]
        dsimp only
        rw [index_known (List.getElem?_eq_getElem hpm_lt), bind_ok, lift, bind_ok, hp1, bind_ok]
        have hp2' : alloc.vec.Vec.push s1 descriptor.register.diagnose.NESTED =
            .ok ⟨s1.val ++ [descriptor.register.diagnose.NESTED], by simp [s1]; omega⟩ := hp2
        dsimp only [s1] at hp2'
        rw [hp2', bind_ok]
        exact ih u ⟨s1.val ++ [descriptor.register.diagnose.NESTED], by simp [s1]; omega⟩
          (by omega) (Nat.lt_trans hu hlt') (by simp [s1]; omega)
  have hloop1 : ∀ (steps : Vec Std.I32) (k : Nat) (path : Vec Std.I32) (i : Std.Usize),
      i.val = k → k ≤ steps.val.length → path.val.length + k ≤ 2 * s.messages.val.length + 2 →
      ∃ out, iterate (fun (pa, j) => descriptor.register.diagnose.Schema.message_place_loop1.body steps pa j)
          (k + 1) (path, i) = .ok out ∧ out.val.length = path.val.length + k := by
    intro steps k
    induction k with
    | zero =>
      intro path i hi _ _
      rw [iterate]
      dsimp only
      unfold descriptor.register.diagnose.Schema.message_place_loop1.body
      have stop : ¬ i > (⟨0, by decide⟩ : Std.Usize) := by change ¬ 0 < i.val; omega
      exact ⟨path, by simp [stop], by simp⟩
    | succ k ih =>
      intro path i hi hle hroom
      rw [iterate]
      dsimp only
      unfold descriptor.register.diagnose.Schema.message_place_loop1.body
      have go : i > (⟨0, by decide⟩ : Std.Usize) := by change 0 < i.val; omega
      let i1 : Std.Usize := ⟨k, by have := i.bound; omega⟩
      have hsub : i - (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 := UScalar.sub_eq_ok_iff.mpr (by change k + 1 = i.val; omega)
      have hlt' : i1.val < steps.val.length := by dsimp [i1]; omega
      have hp : alloc.vec.Vec.push path steps.val[i1.val] = .ok ⟨path.val ++ [steps.val[i1.val]], by simp; omega⟩ :=
        alloc.vec.Vec.push_of_lt path _ (by omega)
      simp only [go, ↓reduceIte, hsub, bind_ok, index_known (List.getElem?_eq_getElem hlt'), hp]
      obtain ⟨out, hout, hlen⟩ := ih ⟨path.val ++ [steps.val[i1.val]], by simp; omega⟩ i1 rfl (by omega) (by simp; omega)
      exact ⟨out, hout, by simp at hlen; omega⟩
  unfold descriptor.register.diagnose.Schema.message_place
  obtain ⟨steps, at_, h0, hat, hslen⟩ := hloop0 m.val m (alloc.vec.Vec.new _) (Nat.le_refl _) hlt (by simp; omega)
  have h0' : descriptor.register.diagnose.Schema.message_place_loop0 m s places (alloc.vec.Vec.new _) = .ok (places, steps, at_) :=
    iterate_mono h0 (by change m.val + 1 ≤ UScalarTy.Usize.size - m.val; omega)
  have hat' : at_.val < places.messages.val.length := by omega
  have hp1 : alloc.vec.Vec.push steps (UScalar.hcast .I32 places.messages.val[at_.val]) =
      .ok ⟨steps.val ++ [UScalar.hcast .I32 places.messages.val[at_.val]], by simp; omega⟩ :=
    alloc.vec.Vec.push_of_lt steps _ (by omega)
  let steps1 : Vec Std.I32 := ⟨steps.val ++ [UScalar.hcast .I32 places.messages.val[at_.val]], by simp; omega⟩
  have hp2 : alloc.vec.Vec.push steps1 descriptor.register.diagnose.MESSAGE =
      .ok ⟨steps1.val ++ [descriptor.register.diagnose.MESSAGE], by simp [steps1]; omega⟩ :=
    alloc.vec.Vec.push_of_lt steps1 _ (by simp [steps1]; omega)
  let steps2 : Vec Std.I32 := ⟨steps1.val ++ [descriptor.register.diagnose.MESSAGE], by simp [steps1]; omega⟩
  have hs2len : steps2.val.length ≤ 2 * s.messages.val.length + 2 := by simp [steps2, steps1]; omega
  obtain ⟨path, h1, hplen⟩ := hloop1 steps2 steps2.val.length (alloc.vec.Vec.new _) (alloc.vec.Vec.len steps2) (alloc.vec.Vec.len_val _) (Nat.le_refl _) (by simp; omega)
  have h1' : descriptor.register.diagnose.Schema.message_place_loop1 steps2 (alloc.vec.Vec.new _) (alloc.vec.Vec.len steps2) = .ok path :=
    iterate_mono h1 (by change steps2.val.length + 1 ≤ UScalarTy.Usize.size - (alloc.vec.Vec.len steps2).val; rw [alloc.vec.Vec.len_val]; omega)
  have hfile : s.messages.val[m.val].file.val < s.files.val.length := linked.message_file _ (List.getElem_mem hlt)
  refine ⟨⟨s.files.val[s.messages.val[m.val].file.val].name, path⟩, ?_, by dsimp only; rw [hplen]; simp; omega⟩
  rw [h0', bind_ok]
  dsimp only
  rw [index_known (List.getElem?_eq_getElem hat'), bind_ok, lift, bind_ok, hp1, bind_ok]
  have hp2' : alloc.vec.Vec.push steps1 descriptor.register.diagnose.MESSAGE = .ok steps2 := hp2
  dsimp only [steps1] at hp2'
  rw [hp2', bind_ok, h1', bind_ok, index_known (List.getElem?_eq_getElem hlt), bind_ok,
    index_known (List.getElem?_eq_getElem hfile), bind_ok, textClone, bind_ok]

private theorem service_place_total {s : descriptor.schema.Schema} {places : descriptor.register.diagnose.Places}
    (linked : Linked s) (hps : places.services.val.length = s.services.val.length)
    (svc : Std.Usize) (hlt : svc.val < s.services.val.length) :
    ∃ p, descriptor.register.diagnose.Schema.service_place s places svc = .ok p ∧ p.path.val.length = 2 := by
  unfold descriptor.register.diagnose.Schema.service_place
  have h2small : 2 < UScalarTy.Usize.size := by decide
  have hp1 : alloc.vec.Vec.push (alloc.vec.Vec.new Std.I32) descriptor.register.diagnose.SERVICE =
      .ok ⟨[descriptor.register.diagnose.SERVICE], by simp; omega⟩ :=
    alloc.vec.Vec.push_of_lt _ _ (by simp; omega)
  have hlt' : svc.val < places.services.val.length := by omega
  have hp2 : alloc.vec.Vec.push ⟨[descriptor.register.diagnose.SERVICE], by simp; omega⟩ (UScalar.hcast .I32 places.services.val[svc.val]) =
      .ok ⟨[descriptor.register.diagnose.SERVICE, UScalar.hcast .I32 places.services.val[svc.val]], by simp; omega⟩ :=
    alloc.vec.Vec.push_of_lt _ _ (by simp; omega)
  have hfile : s.services.val[svc.val].file.val < s.files.val.length := linked.service_file _ (List.getElem_mem hlt)
  refine ⟨⟨s.files.val[s.services.val[svc.val].file.val].name, ⟨[descriptor.register.diagnose.SERVICE, UScalar.hcast .I32 places.services.val[svc.val]], by simp; omega⟩⟩, ?_, rfl⟩
  rw [hp1, bind_ok, index_known (List.getElem?_eq_getElem hlt'), bind_ok, lift, bind_ok, hp2, bind_ok,
    index_known (List.getElem?_eq_getElem hlt), bind_ok, index_known (List.getElem?_eq_getElem hfile), bind_ok, textClone, bind_ok]

private theorem option_of_total (place : descriptor.register.diagnose.Place) (opts : Std.I32) (tag : Std.U32)
    (room : place.path.val.length + 2 < UScalarTy.Usize.size) :
    ∃ p, descriptor.register.diagnose.option_of place opts tag = .ok p ∧ p.path.val.length = place.path.val.length + 2 := by
  unfold descriptor.register.diagnose.option_of
  have hp1 : alloc.vec.Vec.push place.path opts = .ok ⟨place.path.val ++ [opts], by simp; omega⟩ :=
    alloc.vec.Vec.push_of_lt _ _ (by omega)
  let v1 : Vec Std.I32 := ⟨place.path.val ++ [opts], by simp; omega⟩
  have hp2 : alloc.vec.Vec.push v1 (UScalar.hcast .I32 tag) =
      .ok ⟨v1.val ++ [UScalar.hcast .I32 tag], by simp [v1]; omega⟩ :=
    alloc.vec.Vec.push_of_lt v1 (UScalar.hcast .I32 tag) (by simp [v1]; omega)
  refine ⟨{ place with path := ⟨v1.val ++ [UScalar.hcast .I32 tag], by simp [v1]; omega⟩ }, ?_, by simp [v1]⟩
  rw [hp1, bind_ok, lift, bind_ok]; dsimp only [v1] at hp2; rw [hp2, bind_ok]

private theorem member_of_total (place : descriptor.register.diagnose.Place) (pos : Std.Usize)
    (room : place.path.val.length + 2 < UScalarTy.Usize.size) :
    ∃ p, descriptor.register.diagnose.member_of place pos = .ok p ∧ p.path.val.length = place.path.val.length + 2 := by
  unfold descriptor.register.diagnose.member_of
  have hp1 : alloc.vec.Vec.push place.path descriptor.register.diagnose.MEMBER =
      .ok ⟨place.path.val ++ [descriptor.register.diagnose.MEMBER], by simp; omega⟩ :=
    alloc.vec.Vec.push_of_lt _ _ (by omega)
  let v1 : Vec Std.I32 := ⟨place.path.val ++ [descriptor.register.diagnose.MEMBER], by simp; omega⟩
  have hp2 : alloc.vec.Vec.push v1 (UScalar.hcast .I32 pos) =
      .ok ⟨v1.val ++ [UScalar.hcast .I32 pos], by simp [v1]; omega⟩ :=
    alloc.vec.Vec.push_of_lt v1 (UScalar.hcast .I32 pos) (by simp [v1]; omega)
  refine ⟨{ place with path := ⟨v1.val ++ [UScalar.hcast .I32 pos], by simp [v1]; omega⟩ }, ?_, by simp [v1]⟩
  rw [hp1, bind_ok, lift, bind_ok]; dsimp only [v1] at hp2; rw [hp2, bind_ok]

private theorem declaration_place_total {s : descriptor.schema.Schema} {places : descriptor.register.diagnose.Places}
    (linked : Linked s) (hps : places.services.val.length = s.services.val.length)
    (svc : Std.Usize) (hlt : svc.val < s.services.val.length) :
    ∃ p, descriptor.register.diagnose.Schema.declaration_place s places svc = .ok p ∧ p.path.val.length ≤ 4 := by
  unfold descriptor.register.diagnose.Schema.declaration_place
  obtain ⟨pl, hpl, hplen⟩ := service_place_total linked hps svc hlt
  obtain ⟨b, hb, _⟩ := Record.has_total s.services.val[svc.val].options s.tags.service
  rw [hpl, bind_ok, index_known (List.getElem?_eq_getElem hlt), bind_ok, hb, bind_ok]
  cases b with
  | false => exact ⟨pl, rfl, by omega⟩
  | true =>
    have h6 : 6 < UScalarTy.Usize.size := by decide
    obtain ⟨p', hp', hplen'⟩ := option_of_total pl descriptor.register.diagnose.SERVICE_OPTIONS s.tags.service (by omega)
    exact ⟨p', hp', by omega⟩

private theorem rpc_place_total {s : descriptor.schema.Schema} {places : descriptor.register.diagnose.Places}
    (linked : Linked s) (hps : places.services.val.length = s.services.val.length)
    (svc rpc : Std.Usize) (hlt : svc.val < s.services.val.length)
    (hrpc : rpc.val < s.services.val[svc.val].methods.val.length) :
    ∃ p, descriptor.register.diagnose.Schema.rpc_place s places svc rpc = .ok p := by
  unfold descriptor.register.diagnose.Schema.rpc_place
  have h8 : 8 < UScalarTy.Usize.size := by decide
  obtain ⟨pl, hpl, hplen⟩ := service_place_total linked hps svc hlt
  obtain ⟨pl1, hpl1, hplen1⟩ := member_of_total pl rpc (by omega)
  obtain ⟨b, hb, _⟩ := Record.has_total s.services.val[svc.val].methods.val[rpc.val].options s.tags.method
  rw [hpl, bind_ok, hpl1, bind_ok, index_known (List.getElem?_eq_getElem hlt), bind_ok,
    index_known (List.getElem?_eq_getElem hrpc), bind_ok, hb, bind_ok]
  cases b with
  | false => exact ⟨pl1, rfl⟩
  | true =>
    obtain ⟨p', hp', _⟩ := option_of_total pl1 descriptor.register.diagnose.METHOD_OPTIONS s.tags.method (by omega)
    exact ⟨p', hp'⟩

private theorem field_place_total {s : descriptor.schema.Schema} {places : descriptor.register.diagnose.Places}
    (linked : Linked s) (valid : ValidMessageNames s)
    (hpm : places.messages.val.length = s.messages.val.length)
    (m f : Std.Usize) (hlt : m.val < s.messages.val.length)
    (hf : f.val < s.messages.val[m.val].fields.val.length) :
    ∃ p, descriptor.register.diagnose.Schema.field_place s places m f = .ok p := by
  have hwide : 2 * s.messages.val.length + 10 < UScalarTy.Usize.size := by
    have : s.messages.val.length ≤ 1099511627776 := linked.wide.messages
    have : 2 * 1099511627776 + 10 < UScalarTy.Usize.size := by decide
    omega
  unfold descriptor.register.diagnose.Schema.field_place
  obtain ⟨pl, hpl, hplen⟩ := message_place_total linked valid hpm m hlt
  obtain ⟨pl1, hpl1, hplen1⟩ := member_of_total pl f (by omega)
  rw [hpl, bind_ok, hpl1, bind_ok]
  cases htag : s.tags.field with
  | none => exact ⟨pl1, rfl⟩
  | some tag =>
    dsimp only
    obtain ⟨b, hb, _⟩ := Record.has_total s.messages.val[m.val].fields.val[f.val].options tag
    rw [index_known (List.getElem?_eq_getElem hlt), bind_ok, index_known (List.getElem?_eq_getElem hf), bind_ok, hb, bind_ok]
    cases b with
    | false => exact ⟨pl1, rfl⟩
    | true =>
      obtain ⟨p', hp', _⟩ := option_of_total pl1 descriptor.register.diagnose.FIELD_OPTIONS tag (by omega)
      exact ⟨p', hp'⟩

/-! ## Unreadable descriptors -/

private theorem file_place_total (bytes : Slice Std.U8) :
    ∃ p, descriptor.register.diagnose.file_place bytes = .ok p := by
  unfold descriptor.register.diagnose.file_place
  obtain ⟨p, hp⟩ := nowhere_ok
  obtain ⟨r, _, hr, rfl, _⟩ := parse_gives bytes
  rw [hp, bind_ok, hr, bind_ok]
  cases r with
  | Err _ => exact ⟨p, rfl⟩
  | Ok rec =>
    dsimp only
    obtain ⟨r1, _, hr1, rfl, _⟩ := string_gives rec ⟨1, by decide⟩
    rw [hr1, bind_ok]
    cases r1 with
    | Ok name => exact ⟨{ p with file := name }, rfl⟩
    | Err _ => exact ⟨p, rfl⟩

private theorem unreadable_total (descriptors : Slice Std.U8) (tags : descriptor.extensions.AuthzExtensions)
    (error : descriptor.RegistrationError) :
    ∃ ds, descriptor.register.diagnose.unreadable descriptors tags error = .ok ds ∧ ds.val ≠ [] := by
  unfold descriptor.register.diagnose.unreadable
  obtain ⟨r, _, hr, rfl, hspec⟩ := parse_gives descriptors
  rw [hr, bind_ok]
  cases r with
  | Err _ => exact everywhere_total error
  | Ok set =>
    have hcost : SchemaTotalBound.allCost set.fields.val ≤ 16777216 := by
      have ⟨most, cost⟩ := parse_cost ((hspec _).mpr rfl)
      exact Nat.le_trans cost most
    have hloop : ∀ (fs : List wire.Field) (found : Vec descriptor.register.diagnose.Diagnostic),
        SchemaTotalBound.allCost fs ≤ 16777216 → found.val.length ≤ 1000 →
        ∃ out, descriptor.register.diagnose.unreadable_loop ⟨fs⟩ tags found = .ok out ∧ out.val.length ≤ 1000 := by
      intro fs
      induction fs with
      | nil => intro found _ hcap; exact ⟨found, rfl, hcap⟩
      | cons f fs ih =>
        intro found hfc hcap
        have hfc_split : SchemaTotalBound.fieldCost f + SchemaTotalBound.allCost fs ≤ 16777216 := by
          simpa [SchemaTotalBound.allCost] using hfc
        change ∃ out, iterate (fun (it, fd) => descriptor.register.diagnose.unreadable_loop.body tags it fd)
            (fs.length + 1 + 1) (⟨f :: fs⟩, found) = .ok out ∧ _
        rw [iterate]
        unfold descriptor.register.diagnose.unreadable_loop.body
        simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
        have hpay : ∃ b, descriptor.record.Field.payload f ⟨1, by decide⟩ = .ok b := by
          unfold descriptor.record.Field.payload
          by_cases hnum : f.number = (⟨1, by decide⟩ : Std.U32)
          · rw [ite_eq_left hnum]; cases f.value <;> exact ⟨_, rfl⟩
          · rw [ite_eq_right hnum]; exact ⟨false, rfl⟩
        obtain ⟨b, hb⟩ := hpay
        rw [hb, bind_ok]
        cases b with
        | false => exact ih found (by omega) hcap
        | true =>
          have hbytes : ∃ rb, descriptor.record.bytes f = .ok rb ∧
              ∀ bs, rb = .Ok bs → bs.val.length ≤ 16777216 := by
            unfold descriptor.record.bytes
            cases hv : f.value with
            | Bytes bs =>
              refine ⟨.Ok bs, rfl, fun bs' heq => ?_⟩
              cases heq
              have : bs.val.length ≤ SchemaTotalBound.fieldCost f := by simp [SchemaTotalBound.fieldCost, hv]
              omega
            | _ => exact ⟨_, rfl, fun _ h => by cases h⟩
          obtain ⟨rb, hrb, hbs_len⟩ := hbytes
          rw [hrb, bind_ok]
          cases rb with
          | Err _ => exact ih found (by omega) hcap
          | Ok bs =>
            dsimp only
            rw [blank_starts, bind_ok]
            have hwide : Wide (blank tags) (bs.val.length + 1) := by
              have hle : bs.val.length ≤ 16777216 := hbs_len bs rfl
              have hbig : 16777216 + 1 ≤ 1099511627776 := by decide
              exact ⟨by simp [blank]; omega, by simp [blank]; omega, by simp [blank]; omega,
                by simp [blank]; omega, by simp [blank]; omega⟩
            obtain ⟨r1, _, hr1, _, _⟩ := file_gives hwide
            rw [hr1, bind_ok]
            cases r1.1 with
            | Ok _ => exact ih found (by omega) hcap
            | Err e =>
              dsimp only
              obtain ⟨p, hp⟩ := file_place_total bs
              obtain ⟨found1, hadd, hcap1, _, _⟩ := add_total found e p hcap
              rw [hp, bind_ok, hadd, bind_ok]
              exact ih found1 (by omega) hcap1
    simp only [alloc.vec.Vec.deref_eq, core.slice.iter.iter_eq_ok, bind_ok]
    obtain ⟨found, hfound, _⟩ := hloop set.fields.val (alloc.vec.Vec.new _) hcost (by simp)
    rw [hfound, bind_ok]
    have hempty : alloc.vec.Vec.is_empty found = .ok (decide (found.val = [])) := by
      unfold alloc.vec.Vec.is_empty
      by_cases h : found.val = [] <;> simp [h]
    rw [hempty, bind_ok]
    by_cases h : found.val = []
    · simp only [h, decide_true, ↓reduceIte]
      exact everywhere_total error
    · exact ⟨found, by simp [h], h⟩

/-! ## Fault collection on a decoded & configured schema -/

private theorem read_resource_total {s : descriptor.schema.Schema} (linked : Ready s)
    (msg : descriptor.schema.Message) (hm : msg ∈ s.messages.val) (known : Slice descriptor.Resource) :
    ∃ r, descriptor.register.diagnose.read_resource s msg known = .ok r := by
  unfold descriptor.register.diagnose.read_resource
  have hfile := List.getElem?_eq_getElem (linked.message_file msg hm)
  obtain ⟨r, _, hr, rfl, hspec⟩ := annotation_gives hfile msg.options descriptor.register.diagnose.RESOURCE linked.resource
  dsimp only
  rw [alloc.vec.Vec.deref_eq, hr, bind_ok]
  cases r with
  | Err e => exact ⟨.Err e, rfl⟩
  | Ok o =>
    cases o with
    | none => exact ⟨.Ok none, rfl⟩
    | some opt =>
      have hfit : Fit opt := annotation_fit ((hspec _).mpr rfl)
      obtain ⟨r1, _, hr1, rfl, _⟩ := resource_gives msg.name hfit true
      have hr1' : descriptor.geometry.Resource.read msg.name opt = .ok r1 := hr1
      dsimp only [core.result.Result.Insts.CoreOpsTry.branch]
      rw [bind_ok]
      dsimp only
      rw [hr1', bind_ok]
      cases r1 with
      | Err e => exact ⟨.Err e, rfl⟩
      | Ok res =>
        obtain ⟨r2, _, hr2, rfl, _⟩ := string_field_gives msg res.name_field
        dsimp only [core.result.Result.Insts.CoreOpsTry.branch]
        rw [bind_ok]
        dsimp only
        rw [hr2, bind_ok]
        cases r2 with
        | Err e => exact ⟨.Err e, rfl⟩
        | Ok u =>
          cases u
          obtain ⟨r3, _, hr3, rfl, _⟩ := distinct_gives res known
          dsimp only [core.result.Result.Insts.CoreOpsTry.branch]
          rw [bind_ok]
          dsimp only
          rw [hr3, bind_ok]
          cases r3 with
          | Err e => exact ⟨.Err e, rfl⟩
          | Ok _ => exact ⟨.Ok (some res), rfl⟩

private theorem blame_service_total {s : descriptor.schema.Schema} {places : descriptor.register.diagnose.Places}
    (linked : Ready s) (fits : FitsPackage s) (valid : ValidMessageNames s)
    (hpm : places.messages.val.length = s.messages.val.length)
    (hps : places.services.val.length = s.services.val.length)
    (svc : Std.Usize) (hlt : svc.val < s.services.val.length)
    (found : Vec descriptor.register.diagnose.Diagnostic) (cap : found.val.length ≤ 1000) :
    ∃ out, descriptor.register.diagnose.blame_service s places svc found = .ok out ∧
      out.val.length ≤ 1000 ∧ found.val.length ≤ out.val.length := by
  have hwide_m : 2 * s.messages.val.length + 10 < UScalarTy.Usize.size := by
    have : s.messages.val.length ≤ 1099511627776 := linked.wide.messages
    have : 2 * 1099511627776 + 10 < UScalarTy.Usize.size := by decide
    omega
  unfold descriptor.register.diagnose.blame_service
  have hfile_s : s.services.val[svc.val].file.val < s.files.val.length := linked.service_file _ (List.getElem_mem hlt)
  obtain ⟨r, _, hr, rfl, _⟩ := service_options_give linked fits hfile_s
  rw [index_known (List.getElem?_eq_getElem hlt), bind_ok, hr, bind_ok]
  have hloop : ∀ (rem : Nat) (fd : Vec descriptor.register.diagnose.Diagnostic) (known : Vec descriptor.Resource) (i : Std.Usize),
      i.val ≤ s.messages.val.length → rem = s.messages.val.length - i.val →
      fd.val.length ≤ 1000 →
      ∃ out, iterate (fun (fd1, kn1, j) => descriptor.register.diagnose.blame_service_loop.body
          s.extension_package s.tags s.core_client s.files s.messages s.enums s.services s.extensions
          s.file_names s.symbols s.links s.annotators places svc fd1 kn1 j) (rem + 1) (fd, known, i) = .ok out ∧
        out.val.length ≤ 1000 ∧ fd.val.length ≤ out.val.length := by
    intro rem
    induction rem with
    | zero =>
      intro fd known i hle hrem hc
      rw [iterate]
      unfold descriptor.register.diagnose.blame_service_loop.body
      have stop : ¬ i < alloc.vec.Vec.len s.messages := mt ShapeBound.below.mp (by omega)
      exact ⟨fd, by simp [stop], hc, Nat.le_refl _⟩
    | succ rem ih =>
      intro fd known i hle hrem hc
      rw [iterate]
      have hilt : i.val < s.messages.val.length := by omega
      have go : i < alloc.vec.Vec.len s.messages := ShapeBound.below.mpr hilt
      by_cases hkn : alloc.vec.Vec.len known < descriptor.register.MAX_RESOURCES
      · have hkn_lt : known.val.length < 2048 := by
          have h : (alloc.vec.Vec.len known).val < descriptor.register.MAX_RESOURCES.val := hkn
          simpa [alloc.vec.Vec.len_val, descriptor.register.MAX_RESOURCES] using h
        by_cases hfull : fd.val.length ≥ 1000
        · have hbody : descriptor.register.diagnose.blame_service_loop.body
              s.extension_package s.tags s.core_client s.files s.messages s.enums s.services s.extensions
              s.file_names s.symbols s.links s.annotators places svc fd known i = .ok (ControlFlow.done fd) := by
            unfold descriptor.register.diagnose.blame_service_loop.body descriptor.register.diagnose.is_full
              descriptor.register.diagnose.MAX_DIAGNOSTICS
            have hd : decide (Slice.len (alloc.vec.Vec.deref fd) ≥ (⟨1000, by decide⟩ : Std.Usize)) = true := by
              apply decide_eq_true; change 1000 ≤ (Slice.len (alloc.vec.Vec.deref fd)).val
              rw [alloc.vec.Vec.deref_eq, Slice.len_val]; exact hfull
            simp only [go, hkn, ↓reduceIte, bind_ok]
            rw [ite_eq_left hd]
          exact ⟨fd, by dsimp only; rw [hbody], hc, Nat.le_refl _⟩
        · have hmfile : s.messages.val[i.val].file.val < s.files.val.length := linked.message_file _ (List.getElem_mem hilt)
          let i1 : Std.Usize := ⟨i.val + 1, by omega⟩
          have hinc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 := UScalar.add_eq_ok_iff.mpr rfl
          have hstep : ∃ fd' known', descriptor.register.diagnose.blame_service_loop.body
              s.extension_package s.tags s.core_client s.files s.messages s.enums s.services s.extensions
              s.file_names s.symbols s.links s.annotators places svc fd known i = .ok (ControlFlow.cont (fd', known', i1)) ∧
              fd'.val.length ≤ 1000 ∧ fd.val.length ≤ fd'.val.length := by
            unfold descriptor.register.diagnose.blame_service_loop.body descriptor.register.diagnose.is_full
              descriptor.register.diagnose.MAX_DIAGNOSTICS
            have hd : decide (Slice.len (alloc.vec.Vec.deref fd) ≥ (⟨1000, by decide⟩ : Std.Usize)) = false := by
              apply decide_eq_false; change ¬ 1000 ≤ (Slice.len (alloc.vec.Vec.deref fd)).val
              rw [alloc.vec.Vec.deref_eq, Slice.len_val]; exact hfull
            simp only [go, hkn, ↓reduceIte, bind_ok]
            rw [ite_eq_right (by rw [hd]; decide), index_known (List.getElem?_eq_getElem hilt), bind_ok,
              index_known (List.getElem?_eq_getElem hlt), bind_ok]
            have hsp : descriptor.register.diagnose.share_package
                { extension_package := s.extension_package, tags := s.tags, core_client := s.core_client, files := s.files,
                  messages := s.messages, enums := s.enums, services := s.services, extensions := s.extensions,
                  file_names := s.file_names, symbols := s.symbols, links := s.links, annotators := s.annotators }
                s.messages.val[i.val].file s.services.val[svc.val].file =
                .ok (decide (s.files.val[s.messages.val[i.val].file.val].package = s.files.val[s.services.val[svc.val].file.val].package)) := by
              unfold descriptor.register.diagnose.share_package
              simp only [index_known (List.getElem?_eq_getElem hmfile), index_known (List.getElem?_eq_getElem hfile_s),
                bind_ok, alloc.string.String.eq]
              exact textEquality _ _
            rw [hsp, bind_ok]
            by_cases hpkg : s.files.val[s.messages.val[i.val].file.val].package = s.files.val[s.services.val[svc.val].file.val].package
            · rw [ite_eq_left (decide_eq_true hpkg)]
              unfold descriptor.register.diagnose.blame_type
              simp only [index_known (List.getElem?_eq_getElem hilt), alloc.vec.Vec.deref_eq, bind_ok]
              obtain ⟨rr, hrr⟩ := read_resource_total linked s.messages.val[i.val] (List.getElem_mem hilt) known
              have hrr' : descriptor.register.diagnose.read_resource
                  { extension_package := s.extension_package, tags := s.tags, core_client := s.core_client, files := s.files,
                    messages := s.messages, enums := s.enums, services := s.services, extensions := s.extensions,
                    file_names := s.file_names, symbols := s.symbols, links := s.links, annotators := s.annotators }
                  s.messages.val[i.val] known = .ok rr := hrr
              rw [hrr', bind_ok]
              cases rr with
              | Ok o =>
                cases o with
                | none => exact ⟨fd, known, by dsimp only; rw [bind_ok, hinc, bind_ok], hc, Nat.le_refl _⟩
                | some res =>
                  have h2049 : 2049 < UScalarTy.Usize.size := by decide
                  have hpush : alloc.vec.Vec.push known res = .ok ⟨known.val ++ [res], by simp; omega⟩ :=
                    alloc.vec.Vec.push_of_lt known res (by omega)
                  exact ⟨fd, ⟨known.val ++ [res], by simp; omega⟩, by dsimp only; rw [hpush, bind_ok, bind_ok, hinc, bind_ok], hc, Nat.le_refl _⟩
              | Err e =>
                obtain ⟨pl, hpl, hplen⟩ := message_place_total linked.toLinked valid hpm i hilt
                obtain ⟨p', hp', _⟩ := option_of_total pl descriptor.register.diagnose.MESSAGE_OPTIONS
                  descriptor.register.diagnose.RESOURCE (by omega)
                obtain ⟨fd1, hadd, hc1, _, hl1⟩ := add_total fd e p' hc
                have hpl' : descriptor.register.diagnose.Schema.message_place
                    { extension_package := s.extension_package, tags := s.tags, core_client := s.core_client, files := s.files,
                      messages := s.messages, enums := s.enums, services := s.services, extensions := s.extensions,
                      file_names := s.file_names, symbols := s.symbols, links := s.links, annotators := s.annotators }
                    places i = .ok pl := hpl
                exact ⟨fd1, known, by dsimp only; rw [hpl', bind_ok, hp', bind_ok, hadd, bind_ok, bind_ok, hinc, bind_ok], hc1, hl1⟩
            · have hnot : decide (s.files.val[s.messages.val[i.val].file.val].package = s.files.val[s.services.val[svc.val].file.val].package) ≠ true := by
                simp [hpkg]
              exact ⟨fd, known, by rw [ite_eq_right hnot, hinc, bind_ok], hc, Nat.le_refl _⟩
          obtain ⟨fd', known', hbody, hc', hl'⟩ := hstep
          dsimp only
          rw [hbody]
          obtain ⟨out, hout, hco, hlo⟩ := ih fd' known' i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega) hc'
          exact ⟨out, hout, hco, Nat.le_trans hl' hlo⟩
      · have hbody : descriptor.register.diagnose.blame_service_loop.body
            s.extension_package s.tags s.core_client s.files s.messages s.enums s.services s.extensions
            s.file_names s.symbols s.links s.annotators places svc fd known i = .ok (ControlFlow.done fd) := by
          unfold descriptor.register.diagnose.blame_service_loop.body; simp [go, hkn]
        exact ⟨fd, by dsimp only; rw [hbody], hc, Nat.le_refl _⟩
  cases r with
  | Ok _ =>
    dsimp only
    rw [bind_ok]
    obtain ⟨out, hout, hco, hlo⟩ := hloop s.messages.val.length found (alloc.vec.Vec.new _) ⟨0, by decide⟩
      (Nat.zero_le _) (by simp) cap
    exact ⟨out, iterate_mono hout (by change s.messages.val.length + 1 ≤ UScalarTy.Usize.size; omega), hco, hlo⟩
  | Err e =>
    dsimp only
    obtain ⟨p, hp, _⟩ := declaration_place_total linked.toLinked hps svc hlt
    obtain ⟨f1, hf1, hc1, _, hl1⟩ := add_total found e p cap
    rw [hp, bind_ok, hf1, bind_ok]
    obtain ⟨out, hout, hco, hlo⟩ := hloop s.messages.val.length f1 (alloc.vec.Vec.new _) ⟨0, by decide⟩
      (Nat.zero_le _) (by simp) hc1
    exact ⟨out, iterate_mono hout (by change s.messages.val.length + 1 ≤ UScalarTy.Usize.size; omega), hco, Nat.le_trans hl1 hlo⟩

/-- `collect_keys_of` always succeeds and preserves `WithinBudget` (even on `.Err`). -/
private theorem collect_keys_of_total {keys : Keys} {n : Nat} (start : WithinBudget keys n)
    (m : descriptor.Method) (room : n + MethodCost m < UScalarTy.Usize.size) :
    ∃ r keys1, descriptor.register.diagnose.collect_keys_of keys m = .ok (r, keys1) ∧
      WithinBudget keys1 (n + MethodCost m) := by
  have hone_lim : ∀ (v : Vec Pattern) (p : Pattern) (xs : List Pattern) (w : Vec Pattern) (r : core.result.Result Unit descriptor.RegistrationError),
      CatalogRegisterMethodsKeys.MergeOneSpec v p xs (.ok (r, w)) → w.val.length ≤ v.val.length + 1 := by
    intro v p xs; induction xs with
    | nil =>
      intro w r h
      rcases h with ⟨_, heq, hlen⟩ | ⟨bad, _⟩
      · cases heq; rw [hlen]; simp
      · cases bad
    | cons x xs ih =>
      intro w r h
      rcases h with ⟨_, ⟨_, heq⟩ | ⟨_, heq⟩⟩ | ⟨_, rest⟩
      · cases heq; omega
      · cases heq; omega
      · exact ih w r rest
  have hmerge_err : ∀ (xs : List Pattern) (v w : Vec Pattern) (e : descriptor.RegistrationError),
      CatalogRegisterMethodsKeys.MergePatternsRel v xs (.ok (.Err e, w)) → w.val.length ≤ v.val.length + xs.length := by
    intro xs; induction xs with
    | nil => intro _ _ _ h; cases h
    | cons x xs ih =>
      intro v w e h
      cases h with
      | err hstep =>
        have h1 := hone_lim _ _ _ _ _ hstep
        simp only [List.length_cons]; omega
      | pushOk hstep tail =>
        have h1 := hone_lim _ _ _ _ _ hstep
        have h2 := ih _ _ _ tail
        simp only [List.length_cons]; omega
  have hcontrib_err : ∀ (k : Keys) (b : Nat) (p : descriptor.Permission) (ps : Slice Pattern)
      (e : descriptor.RegistrationError) (k' : Keys),
      WithinBudget k b → descriptor.register.add_key_value k p ps = .ok (.Err e, k') →
      WithinBudget k' (b + 1 + ps.val.length) := by
    intro k b p ps e k' hwb h
    have hex := (CatalogRegisterMethodsKeys.add_key_value_exact_iff k p ps (.ok (.Err e, k'))).mp h
    cases hex with
    | conflict _ _ _ _ _ => exact hwb.more (by omega)
    | mergeErr i hi merged _ _ _ _ hstep heq =>
      have hml := hmerge_err ps.val _ merged _ hstep
      have hold := hwb.2 _ (List.getElem_mem hi)
      refine ⟨by rw [heq]; simp; have := hwb.1; omega, fun x hx => ?_⟩
      rw [heq] at hx
      rcases List.mem_or_eq_of_mem_set hx with prev | rfl
      · have := hwb.2 x prev; omega
      · dsimp; omega
  have hreq : ∀ (rs : List descriptor.Requirement) (k : Keys) (b : Nat),
      WithinBudget k b → b + (rs.map RequirementCost).sum < UScalarTy.Usize.size →
      ∃ r k', descriptor.register.collect_method_keys_loop ⟨rs⟩ k = .ok (r, k') ∧
        WithinBudget k' (b + (rs.map RequirementCost).sum) := by
    intro rs
    induction rs with
    | nil => intro k b hb _; exact ⟨.Ok (), k, rfl, by simpa using hb⟩
    | cons req rs ih =>
      intro k b hb hroom
      rw [List.map_cons, List.sum_cons] at hroom
      change ∃ r k', iterate (fun z => descriptor.register.collect_method_keys_loop.body z.1 z.2)
          (rs.length + 1 + 1) (⟨req :: rs⟩, k) = .ok (r, k') ∧ _
      rw [iterate]
      unfold descriptor.register.collect_method_keys_loop.body
      simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
      obtain ⟨res, ans, hrun, hview, hspec⟩ := add_key_gives hb req (by omega)
      rw [hrun, bind_ok]
      cases hview with
      | ok =>
        rename_i k1
        obtain ⟨ps, ht, hc⟩ := (hspec _).mpr rfl
        have hbl := binding_limit ht
        have hb' : WithinBudget k1 (b + RequirementCost req) :=
          (contribution_limit hb hc).more (by unfold RequirementCost; omega)
        obtain ⟨r', k', hk', hwk'⟩ := ih k1 (b + RequirementCost req) hb' (by omega)
        exact ⟨r', k', hk', hwk'.more (by rw [List.map_cons, List.sum_cons]; omega)⟩
      | err =>
        rename_i e k'
        have hwb' : WithinBudget k' (b + RequirementCost req) := by
          unfold descriptor.register.add_key at hrun
          obtain ⟨ps, _, htp, rfl, huniq⟩ := targets_give req.binding
          rw [htp, bind_ok] at hrun
          have hbl := binding_limit ((huniq _).mpr rfl)
          exact (hcontrib_err k b req.permission ps e k' hb hrun).more (by unfold RequirementCost; omega)
        exact ⟨.Err e, k', rfl, hwb'.more (by rw [List.map_cons, List.sum_cons]; omega)⟩
  have hwr : ∀ (gs : List descriptor.Permission) (ps parents : Vec Pattern) (upsert : Bool)
      (short : parents.val.length ≤ ps.val.length) (k : Keys) (b : Nat),
      WithinBudget k b → b + (gs.map (GuardCost ps)).sum < UScalarTy.Usize.size →
      ∃ r k', descriptor.register.collect_writer_keys_loop ⟨gs⟩ k ps upsert parents = .ok (r, k') ∧
        WithinBudget k' (b + (gs.map (GuardCost ps)).sum) := by
    intro gs ps parents upsert short
    induction gs with
    | nil => intro k b hb _; exact ⟨.Ok (), k, rfl, by simpa using hb⟩
    | cons g gs ih =>
      intro k b hb hroom
      rw [List.map_cons, List.sum_cons] at hroom
      have hgc : GuardCost ps g = 2 * (1 + ps.val.length) := rfl
      rw [hgc] at hroom
      change ∃ r k', iterate (fun z => descriptor.register.collect_writer_keys_loop.body ps upsert parents z.1 z.2)
          (gs.length + 1 + 1) (⟨g :: gs⟩, k) = .ok (r, k') ∧ _
      rw [iterate]
      unfold descriptor.register.collect_writer_keys_loop.body
      simp only [core.slice.iter.IteratorSliceIter.next_cons, alloc.vec.Vec.deref_eq, bind_ok]
      obtain ⟨res1, ans1, hrun1, hv1, hsp1⟩ := contribute_gives g ps hb (by omega)
      rw [hrun1, bind_ok]
      cases hv1 with
      | err =>
        rename_i e k'
        have hwb' : WithinBudget k' (b + ((g :: gs).map (GuardCost ps)).sum) :=
          (hcontrib_err k b g ps e k' hb hrun1).more (by rw [List.map_cons, List.sum_cons, hgc]; omega)
        exact ⟨.Err e, k', rfl, hwb'⟩
      | ok =>
        rename_i k1
        have hb1 := contribution_limit hb ((hsp1 _).mpr rfl)
        cases upsert with
        | false =>
          obtain ⟨r', k', hk', hwk'⟩ := ih k1 (b + 1 + ps.val.length) hb1 (by omega)
          exact ⟨r', k', hk', hwk'.more (by rw [List.map_cons, List.sum_cons, hgc]; omega)⟩
        | true =>
          obtain ⟨res2, ans2, hrun2, hv2, hsp2⟩ := contribute_gives g parents hb1 (by omega)
          rw [hrun2, bind_ok]
          cases hv2 with
          | err =>
            rename_i e k2
            have hwb2 : WithinBudget k2 (b + ((g :: gs).map (GuardCost ps)).sum) :=
              (hcontrib_err k1 (b + 1 + ps.val.length) g parents e k2 hb1 hrun2).more
                (by rw [List.map_cons, List.sum_cons, hgc]; omega)
            exact ⟨.Err e, k2, rfl, hwb2⟩
          | ok =>
            rename_i k2
            have hb2 : WithinBudget k2 (b + GuardCost ps g) :=
              (contribution_limit hb1 ((hsp2 _).mpr rfl)).more (by rw [hgc]; omega)
            obtain ⟨r', k', hk', hwk'⟩ := ih k2 (b + GuardCost ps g) hb2 (by rw [hgc]; omega)
            exact ⟨r', k', hk', hwk'.more (by rw [List.map_cons, List.sum_cons]; omega)⟩
  unfold descriptor.register.diagnose.collect_keys_of
  unfold MethodCost at room
  obtain ⟨r1, k1, hk1, hwk1⟩ := hreq m.requirements.val keys n start (by omega)
  have hk1' : descriptor.register.collect_method_keys keys (alloc.vec.Vec.deref m.requirements) = .ok (r1, k1) := hk1
  dsimp only
  rw [hk1', bind_ok]
  cases r1 with
  | Err e => exact ⟨.Err e, k1, rfl, hwk1.more (by unfold MethodCost; omega)⟩
  | Ok u =>
    cases u
    dsimp only [core.result.Result.Insts.CoreOpsTry.branch]
    rw [bind_ok]
    unfold descriptor.register.collect_writer_keys
    cases hw : m.writer with
    | none => exact ⟨.Ok (), k1, rfl, hwk1.more (by unfold MethodCost WriterCost; rw [hw]; dsimp only; omega)⟩
    | some w =>
      unfold WriterCost at room; rw [hw] at room; dsimp only at room
      have cnt : (AllGuards w.shape.messages.val).length < UScalarTy.Usize.size := by
        have step (gs : List descriptor.Permission) : gs.length ≤ (gs.map (GuardCost w.binding.patterns)).sum := by
          induction gs with
          | nil => exact Nat.le_refl _
          | cons _ _ ih => rw [List.length_cons, List.map_cons, List.sum_cons, GuardCost]; omega
        exact Nat.lt_of_le_of_lt (step _) (by omega)
      obtain ⟨parents, _, hpar, rfl, huniq⟩ := parents_give w.binding.patterns
      have hshort : parents.val.length ≤ w.binding.patterns.val.length := by
        simpa using parents_length ((huniq _).mpr rfl)
      obtain ⟨gs, hgs, hord⟩ := guard_list w.shape cnt
      obtain ⟨r2, k2, hk2, hwk2⟩ := hwr gs.val w.binding.patterns parents (UpsertGuard w) hshort k1
        (n + (m.requirements.val.map RequirementCost).sum) hwk1 (by rw [hord]; omega)
      refine ⟨r2, k2, ?_, by rw [hord] at hwk2; exact hwk2.more (by unfold MethodCost WriterCost; rw [hw]; dsimp only; omega)⟩
      cases decl : w.upsert_declared <;> cases op : w.operation <;>
        simp only [decl, op, UpsertGuard, Bool.false_eq_true, ite_false, ite_true, bind_ok, hpar, hgs,
          alloc.vec.Vec.deref_eq, core.slice.iter.iter_eq_ok] at hk2 ⊢ <;> exact hk2

private theorem blame_uses_total
    (api : descriptor.register.diagnose.Roster) (methods : Slice descriptor.Method)
    (places : Slice descriptor.register.diagnose.Place)
    (found : Vec descriptor.register.diagnose.Diagnostic) (cap : found.val.length ≤ 1000)
    (hcount : methods.val.length ≤ 2 * 16777216)
    (hshort : ∀ m ∈ methods.val, Table.Short m.rpc.bytes.val)
    (hsmall : ∀ m ∈ methods.val, SmallMethod m)
    (hown : api.resources.val.length ≤ 2048 * 16777216)
    (hapi : ∀ t, api.logical = some t → t.bytes.val.length + 8 < UScalarTy.Usize.size) :
    ∃ out, descriptor.register.diagnose.blame_uses api methods places found = .ok out ∧ out.val.length ≤ 1000 := by
  have hroom := catalog_room hown hcount hsmall
  have hkey_sum : (methods.val.map MethodCost).sum < UScalarTy.Usize.size := hroom.1
  have href_sum : api.resources.val.length + (methods.val.map ReferenceCost).sum < UScalarTy.Usize.size := hroom.2
  have h2m : 2 * (2 * 16777216) + 1 < UScalarTy.Usize.size := by decide
  obtain ⟨t0, ht0, htab0⟩ := NameTables.nothing
  have hloop : ∀ (rem : Nat) (fd : Vec descriptor.register.diagnose.Diagnostic)
      (tbl : descriptor.schema.table.Table) (ns : List Str) (keys : Keys) (m : Std.Usize),
      m.val ≤ methods.val.length → rem = methods.val.length - m.val →
      fd.val.length ≤ 1000 → NameTables.Numbers tbl (NameTables.spellings id ns) →
      ns.length ≤ m.val → WithinBudget keys ((methods.val.take m.val).map MethodCost).sum →
      ∃ out keys', iterate (fun (fd1, tbl1, ks1, j) =>
          descriptor.register.diagnose.blame_uses_loop.body methods places fd1 tbl1 ks1 j)
          (rem + 1) (fd, tbl, keys, m) = .ok (out, keys') ∧ out.val.length ≤ 1000 := by
    intro rem
    induction rem with
    | zero =>
      intro fd tbl ns keys m hle hrem hc _ _ _
      rw [iterate]
      unfold descriptor.register.diagnose.blame_uses_loop.body
      have stop : ¬ m < Slice.len methods := fun h => by
        have : m.val < (Slice.len methods).val := h
        rw [Slice.len_val] at this; omega
      exact ⟨fd, keys, by simp [stop], hc⟩
    | succ rem ih =>
      intro fd tbl ns keys m hle hrem hc htbl hnslen hwb
      rw [iterate]
      unfold descriptor.register.diagnose.blame_uses_loop.body
      have hmlt : m.val < methods.val.length := by omega
      have go : m < Slice.len methods := by change m.val < (Slice.len methods).val; rw [Slice.len_val]; exact hmlt
      simp only [go, ↓reduceIte]
      by_cases hplt : m < Slice.len places
      · have hplt' : m.val < places.val.length := by
          have h : m.val < (Slice.len places).val := hplt
          rwa [Slice.len_val] at h
        simp only [hplt, ↓reduceIte, Slice.index_usize_of_lt methods m hmlt, bind_ok]
        let meth := methods.val[m.val]
        obtain ⟨r1, tbl1, ns1, hdecl, htbl1, hnslen1⟩ : ∃ r1 tbl1 ns1,
            descriptor.register.declare_once tbl meth = .ok (r1, tbl1) ∧
            NameTables.Numbers tbl1 (NameTables.spellings id ns1) ∧ ns1.length ≤ m.val + 1 := by
          unfold descriptor.register.declare_once
          by_cases hold : meth.rpc.bytes.val ∈ NameTables.spellings id ns
          · exact ⟨.Err .DuplicateOption, tbl, ns, NameTables.add_known htbl meth.rpc .DuplicateOption hold, htbl, by omega⟩
          · obtain ⟨tbl', hadd, htbl'⟩ := NameTables.add_new htbl meth.rpc .DuplicateOption hold
              (by simp [NameTables.spellings]; omega) (hshort meth (List.getElem_mem hmlt))
            exact ⟨.Ok (), tbl', ns ++ [meth.rpc], hadd, by simpa [NameTables.spellings] using htbl', by simp; omega⟩
        rw [hdecl, bind_ok]
        have htake : ((methods.val.take (m.val + 1)).map MethodCost).sum =
            ((methods.val.take m.val).map MethodCost).sum + MethodCost meth := by
          rw [List.take_add_one, List.getElem?_eq_getElem hmlt, Option.toList_some, List.map_append,
            List.map_cons, List.map_nil, List.sum_append_nat, List.sum_cons, List.sum_nil, Nat.add_zero]
        have htake_le : ((methods.val.take (m.val + 1)).map MethodCost).sum ≤ (methods.val.map MethodCost).sum := by
          have := congrArg (fun l => (l.map MethodCost).sum) (List.take_append_drop (m.val + 1) methods.val)
          rw [List.map_append, List.sum_append_nat] at this; omega
        obtain ⟨r2, keys1, hck, hwb1⟩ := collect_keys_of_total hwb meth (by omega)
        let m1 : Std.Usize := ⟨m.val + 1, by have := methods.bound; omega⟩
        have hinc : m + (⟨1, by decide⟩ : Std.Usize) = Result.ok m1 := UScalar.add_eq_ok_iff.mpr rfl
        cases r1 with
        | Ok _ =>
          dsimp only
          rw [hck, bind_ok]
          cases r2 with
          | Ok _ =>
            dsimp only
            rw [hinc, bind_ok]
            exact ih fd tbl1 ns1 keys1 m1 (by dsimp [m1]; omega) (by dsimp [m1]; omega) hc htbl1 hnslen1 (htake ▸ hwb1)
          | Err e2 =>
            dsimp only
            obtain ⟨fd2, hf2, hcap2, _, _⟩ := add_total fd e2 places.val[m.val] hc
            rw [Slice.index_usize_of_lt places m hplt', bind_ok, place_clone, bind_ok, hf2, bind_ok, hinc, bind_ok]
            exact ih fd2 tbl1 ns1 keys1 m1 (by dsimp [m1]; omega) (by dsimp [m1]; omega) hcap2 htbl1 hnslen1 (htake ▸ hwb1)
        | Err e =>
          dsimp only
          obtain ⟨fd1, hf1, hcap1, _, _⟩ := add_total fd e places.val[m.val] hc
          rw [Slice.index_usize_of_lt places m hplt', bind_ok, place_clone, bind_ok, hf1, bind_ok, hck, bind_ok]
          cases r2 with
          | Ok _ =>
            dsimp only
            rw [hinc, bind_ok]
            exact ih fd1 tbl1 ns1 keys1 m1 (by dsimp [m1]; omega) (by dsimp [m1]; omega) hcap1 htbl1 hnslen1 (htake ▸ hwb1)
          | Err e2 =>
            dsimp only
            obtain ⟨fd2, hf2, hcap2, _, _⟩ := add_total fd1 e2 places.val[m.val] hcap1
            rw [bind_ok, place_clone, bind_ok, hf2, bind_ok, hinc, bind_ok]
            exact ih fd2 tbl1 ns1 keys1 m1 (by dsimp [m1]; omega) (by dsimp [m1]; omega) hcap2 htbl1 hnslen1 (htake ▸ hwb1)
      · exact ⟨fd, keys, by simp [hplt], hc⟩
  unfold descriptor.register.diagnose.blame_uses
  obtain ⟨fd1, keys1, h1, hcap1⟩ := hloop methods.val.length found t0 [] (alloc.vec.Vec.new _) ⟨0, by decide⟩
    (Nat.zero_le _) (by simp) cap htab0 (by simp) (by simp [WithinBudget])
  have h1' : descriptor.register.diagnose.blame_uses_loop methods places found t0 (alloc.vec.Vec.new _) ⟨0, by decide⟩ = .ok (fd1, keys1) :=
    iterate_mono h1 (by have := methods.bound; change methods.val.length + 1 ≤ UScalarTy.Usize.size; omega)
  simp only [ht0, h1', bind_ok]
  have hempty : alloc.vec.Vec.is_empty fd1 = .ok (decide (fd1.val = [])) := by
    unfold alloc.vec.Vec.is_empty; by_cases h : fd1.val = [] <;> simp [h]
  rw [hempty, bind_ok]
  by_cases he : fd1.val = []
  · simp only [he, decide_true, ↓reduceIte, alloc.vec.Vec.deref_eq]
    unfold descriptor.register.diagnose.blame_references descriptor.register.diagnose.blame_references_loop
    have hbloop : ∀ (rem : Nat) (fd : Vec descriptor.register.diagnose.Diagnostic) (m : Std.Usize),
        m.val ≤ methods.val.length → rem = methods.val.length - m.val → fd.val.length ≤ 1000 →
        ∃ out, iterate (fun (fd', j) => descriptor.register.diagnose.blame_references_loop.body
            api methods keys1 places fd' j) (rem + 1) (fd, m) = .ok out ∧ out.val.length ≤ 1000 := by
      intro rem
      induction rem with
      | zero =>
        intro fd m hle hrem hc
        rw [iterate]
        unfold descriptor.register.diagnose.blame_references_loop.body
        have stop : ¬ m < Slice.len methods := fun h => by
          have : m.val < (Slice.len methods).val := h
          rw [Slice.len_val] at this; omega
        exact ⟨fd, by simp [stop], hc⟩
      | succ rem ih =>
        intro fd m hle hrem hc
        rw [iterate]
        unfold descriptor.register.diagnose.blame_references_loop.body
        have hmlt : m.val < methods.val.length := by omega
        have go : m < Slice.len methods := by change m.val < (Slice.len methods).val; rw [Slice.len_val]; exact hmlt
        simp only [go, ↓reduceIte]
        by_cases hplt : m < Slice.len places
        · have hplt' : m.val < places.val.length := by
            have h : m.val < (Slice.len places).val := hplt
            rwa [Slice.len_val] at h
          simp only [hplt, ↓reduceIte]
          have hcheck : ∃ rc, descriptor.register.diagnose.check_references api methods m keys1 = .ok rc := by
            unfold descriptor.register.diagnose.check_references
            obtain ⟨left1, rest, hsp1, hcat1, hlen1⟩ := split_at_spec methods m (by omega)
            have hrest_val : rest.val = methods.val.drop m.val := by
              have := congrArg (List.drop m.val) hcat1.symm
              rw [List.drop_append_of_le_length (by omega), ← hlen1, List.drop_length, List.nil_append, hlen1] at this
              exact this.symm
            obtain ⟨one, rest2, hsp2, hcat2, hlen2⟩ := split_at_spec rest ⟨1, by decide⟩ (by rw [hrest_val]; simp; omega)
            have hone : one.val = [methods.val[m.val]] := by
              have h1_len : one.val.length = 1 := hlen2
              have h1 := congrArg (List.take 1) hcat2.symm
              rw [List.take_append_of_le_length (by omega), ← h1_len, List.take_length, h1_len] at h1
              rw [← h1, hrest_val, List.drop_eq_getElem_cons hmlt]; rfl
            obtain ⟨rf, _, hrf, rfl, _⟩ := filters_give api.available.resources one keys1
            rw [hsp1, bind_ok]
            dsimp only
            rw [hsp2, bind_ok]
            dsimp only
            rw [alloc.vec.Vec.deref_eq, hrf, bind_ok]
            cases rf with
            | Err e => exact ⟨.Err e, rfl⟩
            | Ok u =>
              cases u
              have hrc_le : api.resources.val.length + (one.val.map ReferenceCost).sum < UScalarTy.Usize.size := by
                rw [hone]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
                have hmem : ReferenceCost methods.val[m.val] ∈ methods.val.map ReferenceCost :=
                  List.mem_map.mpr ⟨_, List.getElem_mem hmlt, rfl⟩
                have := mem_le_sum hmem; omega
              obtain ⟨rr, _, hrr, rfl, _⟩ := references_give api.resources api.available one api.logical hapi hrc_le
              dsimp only [core.result.Result.Insts.CoreOpsTry.branch]
              rw [bind_ok]
              dsimp only
              rw [alloc.vec.Vec.deref_eq, hrr, bind_ok]
              cases rr with
              | Ok _ => exact ⟨.Ok (), rfl⟩
              | Err e => exact ⟨.Err e, rfl⟩
          obtain ⟨rc, hrc⟩ := hcheck
          rw [hrc, bind_ok]
          let m1 : Std.Usize := ⟨m.val + 1, by have := methods.bound; omega⟩
          have hinc : m + (⟨1, by decide⟩ : Std.Usize) = Result.ok m1 := UScalar.add_eq_ok_iff.mpr rfl
          cases rc with
          | Ok _ =>
            dsimp only
            rw [bind_ok, hinc, bind_ok]
            exact ih fd m1 (by dsimp [m1]; omega) (by dsimp [m1]; omega) hc
          | Err e =>
            dsimp only
            obtain ⟨fd', hf', hc', _, _⟩ := add_total fd e places.val[m.val] hc
            rw [Slice.index_usize_of_lt places m hplt', bind_ok, place_clone, bind_ok, hf', bind_ok, hinc, bind_ok]
            exact ih fd' m1 (by dsimp [m1]; omega) (by dsimp [m1]; omega) hc'
        · exact ⟨fd, by simp [hplt], hc⟩
    obtain ⟨out, hout, hco⟩ := hbloop methods.val.length fd1 ⟨0, by decide⟩ (Nat.zero_le _) (by simp) hcap1
    exact ⟨out, iterate_mono hout (by have := methods.bound; change methods.val.length + 1 ≤ UScalarTy.Usize.size; omega), hco⟩
  · exact ⟨fd1, by simp [he], hcap1⟩

/-! ## `blame_guards`, `read_methods`, `find_faults` and `explain` -/

private theorem push_sibling_err_same {schema : descriptor.schema.Schema} {index : Std.Usize}
    {pkg target : Str} {rs : Slice descriptor.Resource} {ms ms' : Vec Member} {e}
    (h : descriptor.register.push_sibling_member schema index pkg rs target ms = .ok (.Err e, ms')) :
    ms' = ms := by
  unfold descriptor.register.push_sibling_member at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨r, _, h⟩ := bind_ok_iff.mp h
  cases r with
  | Err _ =>
    dsimp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    rw [bind_ok] at h
    dsimp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, pure] at h
    rw [bind_ok, bind_ok] at h
    exact (Prod.mk.inj (Result.ok.inj h)).2.symm
  | Ok _ =>
    dsimp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    rw [bind_ok] at h
    obtain ⟨b, _, h⟩ := bind_ok_iff.mp h
    cases b with
    | false => cases h
    | true =>
      obtain ⟨b1, _, h⟩ := bind_ok_iff.mp h
      cases b1 with
      | true =>
        obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
        obtain ⟨r1, _, h⟩ := bind_ok_iff.mp h
        cases r1 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at h
          exact (Prod.mk.inj (Result.ok.inj h)).2.symm
        | Ok _ =>
          simp only [bind_ok] at h
          obtain ⟨b2, _, h⟩ := bind_ok_iff.mp h
          cases b2 with
          | false => cases h
          | true =>
            obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
            cases h
      | false =>
        obtain ⟨b2, _, h⟩ := bind_ok_iff.mp h
        cases b2 with
        | true =>
          obtain ⟨r1, _, h⟩ := bind_ok_iff.mp h
          cases r1 with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at h
            exact (Prod.mk.inj (Result.ok.inj h)).2.symm
          | Ok _ =>
            simp only [bind_ok] at h
            obtain ⟨b3, _, h⟩ := bind_ok_iff.mp h
            cases b3 with
            | true => cases h
            | false =>
              obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
              obtain ⟨r2, _, h⟩ := bind_ok_iff.mp h
              cases r2 with
              | Err _ =>
                simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at h
                exact (Prod.mk.inj (Result.ok.inj h)).2.symm
              | Ok _ =>
                simp only [bind_ok] at h
                obtain ⟨b4, _, h⟩ := bind_ok_iff.mp h
                cases b4 with
                | false => cases h
                | true =>
                  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
                  cases h
        | false =>
          obtain ⟨b3, _, h⟩ := bind_ok_iff.mp h
          cases b3 with
          | false => cases h
          | true =>
            obtain ⟨r1, _, h⟩ := bind_ok_iff.mp h
            cases r1 with
            | Err _ =>
              simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at h
              exact (Prod.mk.inj (Result.ok.inj h)).2.symm
            | Ok _ =>
              simp only [bind_ok] at h
              obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
              obtain ⟨r2, _, h⟩ := bind_ok_iff.mp h
              cases r2 with
              | Err _ =>
                simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at h
                exact (Prod.mk.inj (Result.ok.inj h)).2.symm
              | Ok _ =>
                simp only [bind_ok] at h
                obtain ⟨b4, _, h⟩ := bind_ok_iff.mp h
                cases b4 with
                | false => cases h
                | true =>
                  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
                  cases h

private theorem merge_import_behavior {imported : Vec descriptor.register.ImportedEntry}
    {entry : descriptor.register.ImportedEntry} {r imported1}
    (h : descriptor.register.merge_service_import imported entry = .ok (r, imported1)) :
    (r = .Ok () ∧ imported1.val = imported.val ++ [entry]) ∨ imported1 = imported := by
  unfold descriptor.register.merge_service_import at h
  dsimp only at h
  obtain ⟨o, _, h⟩ := bind_ok_iff.mp h
  cases o with
  | none =>
    obtain ⟨ie, hie, h⟩ := bind_ok_iff.mp h
    obtain ⟨v, hv, h⟩ := bind_ok_iff.mp h
    have hpush := alloc.vec.Vec.push_eq_ok_iff.mp hv
    have hie' : ie = entry := Result.ok.inj (hie.symm.trans (CatalogReady.entry_same entry))
    cases h
    exact .inl ⟨rfl, by rw [hpush, hie']⟩
  | some prior =>
    obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
    obtain ⟨r1, _, h⟩ := bind_ok_iff.mp h
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at h
      exact .inr (Prod.mk.inj (Result.ok.inj h)).2.symm
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      cases val <;> exact .inr (Prod.mk.inj (Result.ok.inj h)).2.symm

private theorem blame_guards_total {bytes : Slice Std.U8} {tags : descriptor.extensions.AuthzExtensions}
    {raw : descriptor.schema.Schema} (decl : Declares bytes tags (.Ok raw))
    (pkg : Str) (a : descriptor.extensions.Annotators)
    (linked : Ready { raw with extension_package := pkg, core_client := false, annotators := a })
    (fits : FitsPackage { raw with extension_package := pkg, core_client := false, annotators := a })
    {places : descriptor.register.diagnose.Places}
    (hpm : places.messages.val.length = raw.messages.val.length)
    (available : Vec descriptor.Resource)
    (hroom : available.val.length + raw.messages.val.length + 1 < UScalarTy.Usize.size)
    (found : Vec descriptor.register.diagnose.Diagnostic) (cap : found.val.length ≤ 1000) :
    ∃ out, descriptor.register.diagnose.blame_guards
        { raw with extension_package := pkg, core_client := false, annotators := a } places available found = .ok out ∧
      out.val.length ≤ 1000 := by
  let s : descriptor.schema.Schema := { raw with extension_package := pkg, core_client := false, annotators := a }
  have hvalid : ValidMessageNames s := fun m hm => declares_msg_names decl m hm
  obtain ⟨hsmall_fields, hfit_opts⟩ := declared_guard_bounds decl
  unfold descriptor.register.diagnose.blame_guards
  obtain ⟨r_wr, _, hr_wr, rfl, _⟩ := writable_gives linked hfit_opts available hroom
  rw [hr_wr, bind_ok]
  cases r_wr with
  | Err _ => exact ⟨found, rfl, cap⟩
  | Ok writable =>
    have hfields : ∀ (m : Std.Usize) (hlt : m.val < s.messages.val.length)
        (fd : Vec descriptor.register.diagnose.Diagnostic), fd.val.length ≤ 1000 →
        ∃ out, descriptor.register.diagnose.blame_fields s places m writable fd = .ok out ∧ out.val.length ≤ 1000 := by
      intro m hlt fd hcf
      unfold descriptor.register.diagnose.blame_fields
      let msg := s.messages.val[m.val]
      have hmsg_mem : msg ∈ s.messages.val := List.getElem_mem hlt
      have hmsg_file : s.files.val[msg.file.val]? = some (s.files.val[msg.file.val]'(linked.message_file msg hmsg_mem)) :=
        List.getElem?_eq_getElem (linked.message_file msg hmsg_mem)
      simp only [index_known (List.getElem?_eq_getElem hlt), bind_ok]
      have hfloop : ∀ (rem : Nat) (fd1 : Vec descriptor.register.diagnose.Diagnostic) (f : Std.Usize),
          f.val ≤ msg.fields.val.length → rem = msg.fields.val.length - f.val → fd1.val.length ≤ 1000 →
          ∃ out, iterate (fun (fd', j) => descriptor.register.diagnose.blame_fields_loop.body
              s.extension_package s.tags s.core_client s.files s.messages s.enums s.services s.extensions
              s.file_names s.symbols s.links s.annotators places m writable msg fd' j)
              (rem + 1) (fd1, f) = .ok out ∧ out.val.length ≤ 1000 := by
        intro rem
        induction rem with
        | zero =>
          intro fd1 f hle hrem hc1
          rw [iterate]
          unfold descriptor.register.diagnose.blame_fields_loop.body
          have stop : ¬ f < alloc.vec.Vec.len msg.fields := mt ShapeBound.below.mp (by omega)
          exact ⟨fd1, by simp [stop], hc1⟩
        | succ rem ih =>
          intro fd1 f hle hrem hc1
          rw [iterate]
          dsimp only
          unfold descriptor.register.diagnose.blame_fields_loop.body
          dsimp only
          have hflt : f.val < msg.fields.val.length := by omega
          have go : f < alloc.vec.Vec.len msg.fields := ShapeBound.below.mpr hflt
          let col := msg.fields.val[f.val]
          have hcol_fit : Fit col.options := hfit_opts msg hmsg_mem col (List.getElem_mem hflt)
          obtain ⟨rc, _, hrc, rfl, _⟩ := guard_column_gives linked fits hsmall_fields msg hmsg_file writable col hcol_fit
          rw [ite_eq_left go, index_known (List.getElem?_eq_getElem hflt), bind_ok]
          have hrc' : descriptor.field_guards.validate_guard_column s msg col writable = .ok rc := hrc
          dsimp only [s] at hrc'
          rw [hrc', bind_ok]
          let f1 : Std.Usize := ⟨f.val + 1, by have := msg.fields.bound; omega⟩
          have hinc : f + (⟨1, by decide⟩ : Std.Usize) = Result.ok f1 := UScalar.add_eq_ok_iff.mpr rfl
          cases rc with
          | Ok _ =>
            dsimp only
            rw [bind_ok, hinc, bind_ok]
            exact ih fd1 f1 (by dsimp [f1]; omega) (by dsimp [f1]; omega) hc1
          | Err e =>
            dsimp only
            obtain ⟨p, hp⟩ := field_place_total linked.toLinked hvalid hpm m f hlt hflt
            obtain ⟨fd2, hadd, hc2, _, _⟩ := add_total fd1 e p hc1
            have hp' : descriptor.register.diagnose.Schema.field_place
                { extension_package := s.extension_package, tags := s.tags, core_client := s.core_client, files := s.files,
                  messages := s.messages, enums := s.enums, services := s.services, extensions := s.extensions,
                  file_names := s.file_names, symbols := s.symbols, links := s.links, annotators := s.annotators }
                places m f = .ok p := hp
            rw [hp', bind_ok, hadd, bind_ok, hinc, bind_ok]
            exact ih fd2 f1 (by dsimp [f1]; omega) (by dsimp [f1]; omega) hc2
      obtain ⟨out, hout, hco⟩ := hfloop msg.fields.val.length fd ⟨0, by decide⟩ (Nat.zero_le _) (by simp) hcf
      exact ⟨out, iterate_mono hout (by have := msg.fields.bound; change msg.fields.val.length + 1 ≤ UScalarTy.Usize.size; omega), hco⟩
    have hmloop : ∀ (rem : Nat) (fd : Vec descriptor.register.diagnose.Diagnostic) (m : Std.Usize),
        m.val ≤ s.messages.val.length → rem = s.messages.val.length - m.val → fd.val.length ≤ 1000 →
        ∃ out, iterate (fun (fd', j) => descriptor.register.diagnose.blame_guards_loop.body
            s places writable fd' j) (rem + 1) (fd, m) = .ok out ∧ out.val.length ≤ 1000 := by
      intro rem
      induction rem with
      | zero =>
        intro fd m hle hrem hc
        rw [iterate]
        unfold descriptor.register.diagnose.blame_guards_loop.body
        have stop : ¬ m < alloc.vec.Vec.len s.messages := mt ShapeBound.below.mp (by omega)
        exact ⟨fd, by simp [stop], hc⟩
      | succ rem ih =>
        intro fd m hle hrem hc
        rw [iterate]
        unfold descriptor.register.diagnose.blame_guards_loop.body
        have hmlt : m.val < s.messages.val.length := by omega
        have go : m < alloc.vec.Vec.len s.messages := ShapeBound.below.mpr hmlt
        simp only [go, ↓reduceIte]
        unfold descriptor.register.diagnose.is_full descriptor.register.diagnose.MAX_DIAGNOSTICS
        simp only [alloc.vec.Vec.deref_eq, bind_ok]
        by_cases hfull : Slice.len fd ≥ (⟨1000, by decide⟩ : Std.Usize)
        · exact ⟨fd, by simp [hfull], hc⟩
        · obtain ⟨fd1, hfd1, hcap1⟩ := hfields m hmlt fd hc
          let m1 : Std.Usize := ⟨m.val + 1, by have := s.messages.bound; omega⟩
          have hinc : m + (⟨1, by decide⟩ : Std.Usize) = Result.ok m1 := UScalar.add_eq_ok_iff.mpr rfl
          simp only [hfull, hfd1, bind_ok, hinc]
          exact ih fd1 m1 (by dsimp [m1]; omega) (by dsimp [m1]; omega) hcap1
    obtain ⟨out, hout, hco⟩ := hmloop s.messages.val.length found ⟨0, by decide⟩ (Nat.zero_le _) (by simp) cap
    exact ⟨out, iterate_mono hout (by have := s.messages.bound; change s.messages.val.length + 1 ≤ UScalarTy.Usize.size; omega), hco⟩

set_option maxHeartbeats 800000 in
private theorem read_methods_total {bytes : Slice Std.U8} {tags : descriptor.extensions.AuthzExtensions}
    {raw : descriptor.schema.Schema} (decl : Declares bytes tags (.Ok raw))
    (pkg : Str) (a : descriptor.extensions.Annotators)
    (p : Selection) (ms : Vec Member) (own : Vec descriptor.Resource) (knownT : KnownTypes)
    (hcfg : p.schema = { raw with extension_package := pkg, core_client := false, annotators := a })
    (hloc : LocalResources p.schema p.package (.Ok p.resources))
    (hapi : AuthzProof.Service.ApiNameResult p.resources.val p.options.api (.Ok p.logical))
    (ready : ReadyForMethods p ms own knownT.resources)
    {places : descriptor.register.diagnose.Places}
    (hps : places.services.val.length = p.schema.services.val.length)
    (found : Vec descriptor.register.diagnose.Diagnostic) (cap : found.val.length ≤ 1000) :
    ∃ methods origins found',
      descriptor.register.diagnose.read_methods p.schema places ms
        ⟨own, knownT, p.logical⟩ found = .ok ((methods, origins), found') ∧
      found'.val.length ≤ 1000 ∧
      methods.val.length ≤ 2 * 16777216 ∧
      (∀ m ∈ methods.val, Table.Short m.rpc.bytes.val ∧ SmallMethod m) := by
  let s := p.schema
  have := ready.linked.indexed
  have hinputs := method_inputs decl pkg false a hcfg ready.linked ready.fits
  have hsizes := combined_sizes (member_sources hloc ready.members) ready.combined
  obtain ⟨_, hrefs, hknown_eq⟩ := ready.references
  have hall := available_sizes ready.linked hsizes hrefs.gathers
  have hall' : SizedList knownT.resources := by rw [← hknown_eq]; exact hall
  have hroom : ApiRoom p.logical := api_short hloc hapi
  obtain ⟨hsrv_cnt, hsrv_sizes⟩ := declared_service_bounds decl
  obtain ⟨hpath_names, hpath_pkgs⟩ := declared_path_bounds decl
  have hsvc_cnt : s.services.val.length ≤ 16777216 := by dsimp [s]; rw [hcfg]; exact hsrv_cnt
  have hsvc_methods : ∀ svc ∈ s.services.val, svc.methods.val.length ≤ 16777216 := by
    intro svc hs; dsimp [s] at hs; rw [hcfg] at hs; exact (hsrv_sizes svc hs).1
  have hpaths : ∀ svc ∈ s.services.val, PathRoom svc := by
    intro svc hs rpc hr
    dsimp [s] at hs; rw [hcfg] at hs
    have sn := (hpath_names svc hs).1
    have rn := (hpath_names svc hs).2 rpc hr
    have big : 67108864 < UScalarTy.Usize.size := by decide
    omega
  have hvalid := members_valid (s := s) hsvc_cnt ready.count ready.entries
  have hroomy : own.val.length + s.messages.val.length < UScalarTy.Usize.size := by
    have few := Nat.le_trans ready.count hinputs.linked.wide.services
    have roster := combined_limit (fun m h => (ready.entries m h).1) ready.combined
    have wide : s.messages.val.length ≤ 1099511627776 := hinputs.linked.wide.messages
    have big : 2048 * 1099511627776 + 1099511627776 < UScalarTy.Usize.size := by decide
    have hmul : own.val.length ≤ 2048 * 1099511627776 := Nat.le_trans roster (Nat.mul_le_mul_left 2048 few)
    omega
  have hmlaws : MethodLaws s knownT.resources p.logical (MethodReaders s knownT.resources p.logical) := by
    refine ⟨?_, ?_, ?_⟩
    · intro svc hs f _ localList loc rpc hr path _ opts _ _ _
      exact standard_layout hinputs hs (local_sizes loc) hr path opts
    · intro svc hs f _ localList loc rpc hr path _ opts fit _ free
      exact explicit_laws hinputs hs hr (local_sizes loc) hall' hroom path fit free
    · intro svc hs f here localList loc rpc hr
      exact unguarded_gives hinputs.fields here (hinputs.paths svc hs f here rpc hr) fun r mem =>
        ⟨local_sizes loc r mem, hinputs.shape (local_sizes loc r mem)⟩
  have hilaws : ∀ entry, FitEntry entry →
      ImportLaw s own knownT.resources p.logical (ReadImportsWith MethodReaders p own knownT.resources) entry := by
    intro entry _
    refine ⟨?_, ?_⟩
    · intro svc hs rpc hr _ opts _ fit _ free
      have here := List.getElem?_eq_getElem (hinputs.linked.service_file svc hs)
      refine within_gives here (Gives.known (index_known here) ?_)
      refine tries (import_resources_gives hinputs.linked hinputs.fits hinputs.options hinputs.fields _ rpc own hroomy)
        (fun rs read => ?_) (by passes)
      exact explicit_reader hinputs hs hr (import_resources_sized hsizes read) hall' hroom entry.method fit free
    · intro svc hs rpc hr
      have here := List.getElem?_eq_getElem (hinputs.linked.service_file svc hs)
      refine within_gives here (Gives.known (index_known here) ?_)
      refine tries (import_resources_gives hinputs.linked hinputs.fits hinputs.options hinputs.fields _ rpc own hroomy)
        (fun rs read => ?_) (by passes)
      have small := import_resources_sized hsizes read
      exact unguarded_gives hinputs.fields here (hinputs.paths svc hs _ here rpc hr) fun r mem => ⟨small r mem, hinputs.shape (small r mem)⟩
  -- Total cost bound over all members (`ms.val.map (MemberCost s)` ≤ `2 * 16777216`).
  have hdistinct : RosterSources p ms := member_sources hloc ready.members
  have htotal_cost : (ms.val.map (MemberCost s)).sum ≤ 2 * 16777216 := by
    have h1 := member_cost hdistinct ready.entries
    have h2 := total_service_cost decl
    have hss : s.services = raw.services := by dsimp [s]; rw [hcfg]
    unfold ServiceWeight at h1
    rw [hss] at h1
    exact Nat.le_trans h1 h2
  have hcost_big : 2 * 16777216 + 10 < UScalarTy.Usize.size := by decide
  have hspelled_short : ∀ m : descriptor.Method, Spelled s m → Table.Short m.rpc.bytes.val := fun m hm =>
    spelled_short decl (by dsimp [s]; rw [hcfg]) hm
  -- `keep` helper
  have hkeep : ∀ (r : core.result.Result descriptor.Method descriptor.RegistrationError)
      (pl : descriptor.register.diagnose.Place)
      (meths : Vec descriptor.Method) (origs : Vec descriptor.register.diagnose.Place)
      (fd : Vec descriptor.register.diagnose.Diagnostic),
      meths.val.length < 2 * 16777216 + 5 → origs.val.length = meths.val.length → fd.val.length ≤ 1000 →
      (∀ m, r = .Ok m → Table.Short m.rpc.bytes.val ∧ SmallMethod m) →
      (∀ m ∈ meths.val, Table.Short m.rpc.bytes.val ∧ SmallMethod m) →
      ∃ meths' origs' fd',
        descriptor.register.diagnose.keep r pl meths origs fd = .ok (meths', origs', fd') ∧
        meths'.val.length ≤ meths.val.length + 1 ∧ origs'.val.length = meths'.val.length ∧
        fd'.val.length ≤ 1000 ∧ ∀ m ∈ meths'.val, Table.Short m.rpc.bytes.val ∧ SmallMethod m := by
    intro r pl meths origs fd hlt heq hcf hr hinv
    unfold descriptor.register.diagnose.keep
    cases r with
    | Err e =>
      dsimp only
      obtain ⟨fd1, hadd, hc1, _, _⟩ := add_total fd e pl hcf
      exact ⟨meths, origs, fd1, by rw [hadd, bind_ok], Nat.le_succ _, heq, hc1, hinv⟩
    | Ok m =>
      have hp1 : alloc.vec.Vec.push meths m = .ok ⟨meths.val ++ [m], by simp; omega⟩ :=
        alloc.vec.Vec.push_of_lt meths m (by omega)
      have hp2 : alloc.vec.Vec.push origs pl = .ok ⟨origs.val ++ [pl], by simp; omega⟩ :=
        alloc.vec.Vec.push_of_lt origs pl (by omega)
      refine ⟨⟨meths.val ++ [m], by simp; omega⟩, ⟨origs.val ++ [pl], by simp; omega⟩, fd,
        by simp [hp1, hp2], by simp, by simp [heq], hcf, ?_⟩
      intro x hx; simp at hx; rcases hx with hx | rfl
      · exact hinv x hx
      · exact hr x rfl
  -- `read_local` for one member
  have hread_local : ∀ (mem : Member) (hmem : mem ∈ ms.val)
      (meths : Vec descriptor.Method) (origs : Vec descriptor.register.diagnose.Place)
      (fd : Vec descriptor.register.diagnose.Diagnostic),
      meths.val.length + (s.services.val[mem.1.val]'(hvalid.2 mem hmem).1).methods.val.length ≤ 2 * 16777216 →
      origs.val.length = meths.val.length → fd.val.length ≤ 1000 →
      (∀ m ∈ meths.val, Table.Short m.rpc.bytes.val ∧ SmallMethod m) →
      ∃ meths' origs' fd',
        descriptor.register.diagnose.read_local s places mem ⟨own, knownT, p.logical⟩ meths origs fd = .ok (meths', origs', fd') ∧
        meths'.val.length ≤ meths.val.length + (s.services.val[mem.1.val]'(hvalid.2 mem hmem).1).methods.val.length ∧
        origs'.val.length = meths'.val.length ∧ fd'.val.length ≤ 1000 ∧
        ∀ m ∈ meths'.val, Table.Short m.rpc.bytes.val ∧ SmallMethod m := by
    intro mem hmem meths origs fd hroom_m heq hcf hinv
    obtain ⟨svc_lt, _⟩ := hvalid.2 mem hmem
    let svc := s.services.val[mem.1.val]
    have hsvc_mem : svc ∈ s.services.val := List.getElem_mem svc_lt
    have hfile_lt : svc.file.val < s.files.val.length := ready.linked.service_file svc hsvc_mem
    have hfile_here : s.files.val[svc.file.val]? = some (s.files.val[svc.file.val]) := List.getElem?_eq_getElem hfile_lt
    unfold descriptor.register.diagnose.read_local
    dsimp only
    obtain ⟨r_loc, _, hr_loc, rfl, hloc_spec⟩ := local_gives' ready.linked (s.files.val[svc.file.val]).package
    rw [index_known (List.getElem?_eq_getElem svc_lt), bind_ok, index_known hfile_here, bind_ok, hr_loc, bind_ok]
    cases r_loc with
    | Err _ => exact ⟨meths, origs, fd, rfl, Nat.le_add_right _ _, heq, hcf, hinv⟩
    | Ok ownLoc =>
      have hownLoc : LocalResources s (s.files.val[svc.file.val]).package (.Ok ownLoc) := (hloc_spec _).mpr rfl
      have hloc_loop : ∀ (rem : Nat) (meths1 : Vec descriptor.Method) (origs1 : Vec descriptor.register.diagnose.Place)
          (fd1 : Vec descriptor.register.diagnose.Diagnostic) (r1 : Std.Usize),
          r1.val ≤ svc.methods.val.length → rem = svc.methods.val.length - r1.val →
          meths1.val.length + rem ≤ 2 * 16777216 → origs1.val.length = meths1.val.length →
          fd1.val.length ≤ 1000 → (∀ m ∈ meths1.val, Table.Short m.rpc.bytes.val ∧ SmallMethod m) →
          ∃ meths' origs' fd',
            iterate (fun (ms1, os1, fd2, j) => descriptor.register.diagnose.read_local_loop.body
              s.extension_package s.tags s.core_client s.files s.messages s.enums s.services s.extensions
              s.file_names s.symbols s.links s.annotators places mem.1 mem.2.1 ⟨own, knownT, p.logical⟩
              svc.file svc.name svc.methods svc.options ownLoc ms1 os1 fd2 j) (rem + 1) (meths1, origs1, fd1, r1) =
              .ok (meths', origs', fd') ∧
            meths'.val.length ≤ meths1.val.length + rem ∧ origs'.val.length = meths'.val.length ∧
            fd'.val.length ≤ 1000 ∧ ∀ m ∈ meths'.val, Table.Short m.rpc.bytes.val ∧ SmallMethod m := by
        intro rem
        induction rem with
        | zero =>
          intro meths1 origs1 fd1 r1 hle hrem _ heq1 hc1 hinv1
          rw [iterate]
          unfold descriptor.register.diagnose.read_local_loop.body
          have stop : ¬ r1 < alloc.vec.Vec.len svc.methods := mt ShapeBound.below.mp (by omega)
          exact ⟨meths1, origs1, fd1, by simp [stop], by omega, heq1, hc1, hinv1⟩
        | succ rem ih =>
          intro meths1 origs1 fd1 r1 hle hrem hroom1 heq1 hc1 hinv1
          rw [iterate]
          dsimp only
          unfold descriptor.register.diagnose.read_local_loop.body
          dsimp only
          have hrlt : r1.val < svc.methods.val.length := by omega
          have go : r1 < alloc.vec.Vec.len svc.methods := ShapeBound.below.mpr hrlt
          let rpc := svc.methods.val[r1.val]
          have hrpc_mem : rpc ∈ svc.methods.val := List.getElem_mem hrlt
          have hrpc_gives : Gives Eq (descriptor.register.Schema.method s svc rpc mem.2.1.required ownLoc knownT.resources p.logical)
              (RpcMeaning s (MethodReaders s knownT.resources p.logical) svc mem.2.1.required ownLoc rpc) := by
            unfold RpcMeaning
            refine rpc_gives ready.linked ready.fits svc hsvc_mem mem.2.1.required (hpaths svc hsvc_mem) rpc hrpc_mem
              ownLoc knownT.resources p.logical _ _ _ ?_ ?_
              (hmlaws.unguarded svc hsvc_mem _ hfile_here ownLoc hownLoc rpc hrpc_mem)
            · intro path word opt fit client stream
              refine within_gives hfile_here (standard_gives hfile_here ?_ (shape_room hownLoc)
                (hmlaws.standard svc hsvc_mem _ hfile_here ownLoc hownLoc rpc hrpc_mem path word opt fit client stream))
              have hfm : s.files.val[svc.file.val] ∈ raw.files.val := by
                have h1 : s.files.val[svc.file.val] ∈ s.files.val := List.getElem_mem hfile_lt
                have hf : s.files = raw.files := by dsimp [s]; rw [hcfg]
                exact hf ▸ h1
              have hsm : svc ∈ raw.services.val := by
                have hs : s.services = raw.services := by dsimp [s]; rw [hcfg]
                exact hs ▸ hsvc_mem
              have pk := hpath_pkgs _ hfm
              have rn := (hpath_names svc hsm).2 rpc hrpc_mem
              have big : 67108864 < UScalarTy.Usize.size := by decide
              omega
            · intro path word opt fit client free
              exact declared_method_gives fit (hmlaws.explicit svc hsvc_mem _ hfile_here ownLoc hownLoc rpc hrpc_mem path word opt fit client free)
          obtain ⟨rm, _, hrm, rfl, hrm_spec⟩ := hrpc_gives
          obtain ⟨pl, hpl⟩ := rpc_place_total ready.linked.toLinked hps mem.1 r1 svc_lt hrlt
          obtain ⟨meths2, origs2, fd2, hkp, hmlen2, heq2, hc2, hinv2⟩ := hkeep rm pl meths1 origs1 fd1 (by omega) heq1 hc1 (fun m hm => by
            have hmean : RpcMeaning s (MethodReaders s knownT.resources p.logical) svc mem.2.1.required ownLoc rpc (.Ok m) :=
              (hrm_spec (.Ok m)).mpr hm.symm
            exact ⟨hspelled_short m ⟨svc, hsvc_mem, rpc, hrpc_mem, (local_method_stated hmean).1⟩,
              local_method_small hinputs (local_sizes hownLoc) hall' hmean⟩) hinv1
          let r2 : Std.Usize := ⟨r1.val + 1, by have := svc.methods.bound; omega⟩
          have hinc : r1 + (⟨1, by decide⟩ : Std.Usize) = Result.ok r2 := UScalar.add_eq_ok_iff.mpr rfl
          rw [ite_eq_left go, index_known (List.getElem?_eq_getElem hrlt), bind_ok, alloc.vec.Vec.deref_eq, alloc.vec.Vec.deref_eq]
          have hrm' : descriptor.register.Schema.method
              { extension_package := s.extension_package, tags := s.tags, core_client := s.core_client, files := s.files,
                messages := s.messages, enums := s.enums, services := s.services, extensions := s.extensions,
                file_names := s.file_names, symbols := s.symbols, links := s.links, annotators := s.annotators }
              { file := svc.file, «name» := svc.name, methods := svc.methods, options := svc.options }
              rpc mem.2.1.required ownLoc knownT.resources p.logical = .ok rm := hrm
          have hpl' : descriptor.register.diagnose.Schema.rpc_place
              { extension_package := s.extension_package, tags := s.tags, core_client := s.core_client, files := s.files,
                messages := s.messages, enums := s.enums, services := s.services, extensions := s.extensions,
                file_names := s.file_names, symbols := s.symbols, links := s.links, annotators := s.annotators }
              places mem.1 r1 = .ok pl := hpl
          rw [hrm', bind_ok, hpl', bind_ok, hkp, bind_ok, hinc, bind_ok]
          obtain ⟨meths', origs', fd', hrec, hmlen', heq', hc', hinv'⟩ :=
            ih meths2 origs2 fd2 r2 (by dsimp [r2]; omega) (by dsimp [r2]; omega) (by omega) heq2 hc2 hinv2
          exact ⟨meths', origs', fd', hrec, by omega, heq', hc', hinv'⟩
      obtain ⟨meths', origs', fd', hrec, hmlen', heq', hc', hinv'⟩ :=
        hloc_loop svc.methods.val.length meths origs fd ⟨0, by decide⟩ (Nat.zero_le _) (by simp) hroom_m heq hcf hinv
      exact ⟨meths', origs', fd', iterate_mono hrec (by have := svc.methods.bound; change svc.methods.val.length + 1 ≤ UScalarTy.Usize.size; omega),
        hmlen', heq', hc', hinv'⟩
  -- `list_imports` for one member
  have hlist_imports : ∀ (mem : Member), mem ∈ ms.val →
      ∀ (imp : Vec descriptor.register.ImportedEntry) (ents : Vec descriptor.register.diagnose.Place)
        (fd : Vec descriptor.register.diagnose.Diagnostic),
      imp.val.length + mem.2.1.imported.val.length ≤ 2 * 16777216 →
      ents.val.length = imp.val.length → fd.val.length ≤ 1000 →
      (∀ e ∈ imp.val, SoundEntry e) →
      ∃ imp' ents' fd',
        descriptor.register.diagnose.list_imports s places mem imp ents fd = .ok (imp', ents', fd') ∧
        imp'.val.length ≤ imp.val.length + mem.2.1.imported.val.length ∧
        ents'.val.length = imp'.val.length ∧ fd'.val.length ≤ 1000 ∧
        ∀ e ∈ imp'.val, SoundEntry e := by
    intro mem hmem imp ents fd hroom_i heq hcf hinv
    obtain ⟨svc_lt, _⟩ := hvalid.2 mem hmem
    obtain ⟨_, svc, at_m, hdecl⟩ := ready.entries mem hmem
    unfold descriptor.register.diagnose.list_imports
    have hloop : ∀ (rem : Nat) (imp1 : Vec descriptor.register.ImportedEntry)
        (ents1 : Vec descriptor.register.diagnose.Place) (fd1 : Vec descriptor.register.diagnose.Diagnostic) (e : Std.Usize),
        e.val ≤ mem.2.1.imported.val.length → rem = mem.2.1.imported.val.length - e.val →
        imp1.val.length + rem ≤ 2 * 16777216 → ents1.val.length = imp1.val.length →
        fd1.val.length ≤ 1000 → (∀ x ∈ imp1.val, SoundEntry x) →
        ∃ imp' ents' fd',
          iterate (fun (im, en, fd2, j) => descriptor.register.diagnose.list_imports_loop.body
            s places mem.1 mem.2.1.imported im en fd2 j) (rem + 1) (imp1, ents1, fd1, e) = .ok (imp', ents', fd') ∧
          imp'.val.length ≤ imp1.val.length + rem ∧ ents'.val.length = imp'.val.length ∧
          fd'.val.length ≤ 1000 ∧ ∀ x ∈ imp'.val, SoundEntry x := by
      intro rem
      induction rem with
      | zero =>
        intro imp1 ents1 fd1 e hle hrem _ heq1 hc1 hinv1
        rw [iterate]
        unfold descriptor.register.diagnose.list_imports_loop.body
        have stop : ¬ e < alloc.vec.Vec.len mem.2.1.imported := mt ShapeBound.below.mp (by omega)
        exact ⟨imp1, ents1, fd1, by simp [stop], by omega, heq1, hc1, hinv1⟩
      | succ rem ih =>
        intro imp1 ents1 fd1 e hle hrem hroom1 heq1 hc1 hinv1
        rw [iterate]
        have helt : e.val < mem.2.1.imported.val.length := by omega
        have go : e < alloc.vec.Vec.len mem.2.1.imported := ShapeBound.below.mpr helt
        let entry := mem.2.1.imported.val[e.val]
        have hentry_sound := entry_sound hdecl entry (List.getElem_mem helt)
        obtain ⟨pl, hpl, hplen⟩ := declaration_place_total ready.linked.toLinked hps mem.1 svc_lt
        have h10small : 10 < UScalarTy.Usize.size := by decide
        have hp1 : alloc.vec.Vec.push pl.path descriptor.register.diagnose.IMPORTED =
            .ok ⟨pl.path.val ++ [descriptor.register.diagnose.IMPORTED], by simp; omega⟩ :=
          alloc.vec.Vec.push_of_lt pl.path _ (by omega)
        let v1_pre : Vec Std.I32 := ⟨pl.path.val ++ [descriptor.register.diagnose.IMPORTED], by simp; omega⟩
        have hp2 : alloc.vec.Vec.push v1_pre (UScalar.hcast .I32 e) =
            .ok ⟨v1_pre.val ++ [UScalar.hcast .I32 e], by simp [v1_pre]; omega⟩ :=
          alloc.vec.Vec.push_of_lt v1_pre _ (by simp [v1_pre]; omega)
        let pl' : descriptor.register.diagnose.Place := { pl with path := ⟨v1_pre.val ++ [UScalar.hcast .I32 e], by simp [v1_pre]; omega⟩ }
        obtain ⟨res, _, hmerge, _, _⟩ := merge_service_import_gives imp1 entry (fun x hx => (hinv1 x hx).2.2) hentry_sound.2.2 (by omega)
        have hbeh := merge_import_behavior hmerge
        let e1 : Std.Usize := ⟨e.val + 1, by have := mem.2.1.imported.bound; omega⟩
        have hinc : e + (⟨1, by decide⟩ : Std.Usize) = Result.ok e1 := UScalar.add_eq_ok_iff.mpr rfl
        have hstep : ∃ ents2 fd2, descriptor.register.diagnose.list_imports_loop.body
            s places mem.1 mem.2.1.imported imp1 ents1 fd1 e = .ok (ControlFlow.cont (res.2, ents2, fd2, e1)) ∧
            res.2.val.length ≤ imp1.val.length + 1 ∧ ents2.val.length = res.2.val.length ∧
            fd2.val.length ≤ 1000 ∧ ∀ x ∈ res.2.val, SoundEntry x := by
          unfold descriptor.register.diagnose.list_imports_loop.body
          dsimp only
          rw [ite_eq_left go, hpl, bind_ok, hp1, bind_ok, lift, bind_ok]
          have hp2' : alloc.vec.Vec.push v1_pre (UScalar.hcast .I32 e) = .ok pl'.path := hp2
          dsimp only [v1_pre] at hp2'
          rw [hp2', bind_ok, index_known (List.getElem?_eq_getElem helt), bind_ok, hmerge, bind_ok]
          rcases hbeh with ⟨hrok, hpush_eq⟩ | hsame
          · rw [hrok]
            have hgt : alloc.vec.Vec.len res.2 > alloc.vec.Vec.len imp1 := by
              change (alloc.vec.Vec.len imp1).val < (alloc.vec.Vec.len res.2).val
              rw [alloc.vec.Vec.len_val, alloc.vec.Vec.len_val, hpush_eq]; simp
            have hpe : alloc.vec.Vec.push ents1 pl' = .ok ⟨ents1.val ++ [pl'], by simp; omega⟩ :=
              alloc.vec.Vec.push_of_lt ents1 pl' (by omega)
            refine ⟨⟨ents1.val ++ [pl'], by simp; omega⟩, fd1,
              by dsimp only; rw [ite_eq_left hgt, hpe, bind_ok, bind_ok, hinc, bind_ok],
              by rw [hpush_eq]; simp, by rw [hpush_eq]; simp [heq1], hc1, ?_⟩
            intro x hx; rw [hpush_eq] at hx; simp at hx
            rcases hx with hx | rfl
            · exact hinv1 x hx
            · exact hentry_sound
          · cases hrr : res.1 with
            | Ok _ =>
              have hngt : ¬ alloc.vec.Vec.len res.2 > alloc.vec.Vec.len imp1 := by
                rw [hsame]; change ¬ (alloc.vec.Vec.len imp1).val < (alloc.vec.Vec.len imp1).val; omega
              exact ⟨ents1, fd1, by dsimp only; rw [ite_eq_right hngt, bind_ok, bind_ok, hinc, bind_ok],
                by rw [hsame]; omega, by rw [hsame]; exact heq1, hc1, by rw [hsame]; exact hinv1⟩
            | Err err =>
              obtain ⟨fd2, hadd, hc2, _, _⟩ := add_total fd1 err pl' hc1
              exact ⟨ents1, fd2, by dsimp only; rw [hadd, bind_ok, bind_ok, hinc, bind_ok],
                by rw [hsame]; omega, by rw [hsame]; exact heq1, hc2, by rw [hsame]; exact hinv1⟩
        obtain ⟨ents2, fd2, hbody, hlen2, heq2, hc2, hinv2⟩ := hstep
        dsimp only
        rw [hbody]
        obtain ⟨imp', ents', fd', hrec, hilen', heq', hc', hinv'⟩ :=
          ih res.2 ents2 fd2 e1 (by dsimp [e1]; omega) (by dsimp [e1]; omega) (by omega) heq2 hc2 hinv2
        exact ⟨imp', ents', fd', hrec, by omega, heq', hc', hinv'⟩
    obtain ⟨imp', ents', fd', hrec, hilen', heq', hc', hinv'⟩ :=
      hloop mem.2.1.imported.val.length imp ents fd ⟨0, by decide⟩ (Nat.zero_le _) (by simp) hroom_i heq hcf hinv
    exact ⟨imp', ents', fd', iterate_mono hrec (by have := mem.2.1.imported.bound; change mem.2.1.imported.val.length + 1 ≤ UScalarTy.Usize.size; omega),
      hilen', heq', hc', hinv'⟩
  -- `read_methods_loop0`
  have hrm0 : ∀ (rem : Nat) (fd : Vec descriptor.register.diagnose.Diagnostic)
      (meths : Vec descriptor.Method) (origs : Vec descriptor.register.diagnose.Place)
      (imp : Vec descriptor.register.ImportedEntry) (ents : Vec descriptor.register.diagnose.Place)
      (req : Option Std.Usize) (m : Std.Usize),
      m.val ≤ ms.val.length → rem = ms.val.length - m.val →
      fd.val.length ≤ 1000 → origs.val.length = meths.val.length → ents.val.length = imp.val.length →
      meths.val.length + imp.val.length + ((ms.val.drop m.val).map (MemberCost s)).sum ≤ 2 * 16777216 →
      (∀ x ∈ meths.val, Table.Short x.rpc.bytes.val ∧ SmallMethod x) →
      (∀ e ∈ imp.val, SoundEntry e) →
      (∀ u, req = some u → u.val < s.services.val.length) →
      ∃ fd1 meths1 origs1 imp1 ents1 req1,
        iterate (fun (f, me, or_, im, en, rq, j) => descriptor.register.diagnose.read_methods_loop0.body
          s places ms ⟨own, knownT, p.logical⟩ f me or_ im en rq j)
          (rem + 1) (fd, meths, origs, imp, ents, req, m) = .ok (fd1, meths1, origs1, imp1, ents1, req1) ∧
        fd1.val.length ≤ 1000 ∧ origs1.val.length = meths1.val.length ∧ ents1.val.length = imp1.val.length ∧
        meths1.val.length + imp1.val.length ≤ 2 * 16777216 ∧
        (∀ x ∈ meths1.val, Table.Short x.rpc.bytes.val ∧ SmallMethod x) ∧
        (∀ e ∈ imp1.val, SoundEntry e) ∧
        (∀ u, req1 = some u → u.val < s.services.val.length) := by
    intro rem
    induction rem with
    | zero =>
      intro fd meths origs imp ents req m hle hrem hcf heqo heqe hbudget hm_inv hi_inv hr_inv
      rw [iterate]
      unfold descriptor.register.diagnose.read_methods_loop0.body
      have stop : ¬ m < Slice.len ms := fun h => by
        have : m.val < (Slice.len ms).val := h
        rw [Slice.len_val] at this; omega
      exact ⟨fd, meths, origs, imp, ents, req, by simp [stop], hcf, heqo, heqe, by omega, hm_inv, hi_inv, hr_inv⟩
    | succ rem ih =>
      intro fd meths origs imp ents req m hle hrem hcf heqo heqe hbudget hm_inv hi_inv hr_inv
      rw [iterate]
      dsimp only
      unfold descriptor.register.diagnose.read_methods_loop0.body
      have hmlt : m.val < ms.val.length := by omega
      have go : m < Slice.len ms := by change m.val < (Slice.len ms).val; rw [Slice.len_val]; exact hmlt
      let mem := ms.val[m.val]
      have hmem : mem ∈ ms.val := List.getElem_mem hmlt
      obtain ⟨svc_lt, _⟩ := hvalid.2 mem hmem
      obtain ⟨_, svc, at_m, hdecl⟩ := ready.entries mem hmem
      have hcost_mem : MemberCost s mem = svc.methods.val.length + SchemaTotalBound.allCost svc.options.fields.val := by
        rw [MemberCost, SlotCost, at_m]; rfl
      have himp_cost : mem.2.1.imported.val.length ≤ SchemaTotalBound.allCost svc.options.fields.val :=
        service_import_cost hdecl
      have hsvc_eq : s.services.val[mem.1.val]'svc_lt = svc :=
        Option.some.inj ((List.getElem?_eq_getElem svc_lt).symm.trans at_m)
      have hdrop : ((ms.val.drop m.val).map (MemberCost s)).sum =
          MemberCost s mem + ((ms.val.drop (m.val + 1)).map (MemberCost s)).sum := by
        rw [List.drop_eq_getElem_cons hmlt, List.map_cons, List.sum_cons]
      rw [hdrop, hcost_mem] at hbudget
      obtain ⟨meths1, origs1, fd1, hrl, hmlen1, heqo1, hc1, hm_inv1⟩ :=
        hread_local mem hmem meths origs fd (by rw [hsvc_eq]; omega) heqo hcf hm_inv
      rw [hsvc_eq] at hmlen1
      obtain ⟨imp1, ents1, fd2, hli, hilen1, heqe1, hc2, hi_inv1⟩ :=
        hlist_imports mem hmem imp ents fd1 (by omega) heqe hc1 hi_inv
      let m1 : Std.Usize := ⟨m.val + 1, by have := ms.bound; omega⟩
      have hinc : m + (⟨1, by decide⟩ : Std.Usize) = Result.ok m1 := UScalar.add_eq_ok_iff.mpr rfl
      simp only [go, ↓reduceIte, Slice.index_usize_of_lt ms m hmlt, bind_ok]
      cases hreq_m : mem.2.1.required with
      | true =>
        simp only [↓reduceIte]
        rw [hrl, bind_ok, hli, bind_ok, hinc, bind_ok]
        exact ih fd2 meths1 origs1 imp1 ents1 (some mem.1) m1 (by dsimp [m1]; omega) (by dsimp [m1]; omega)
          hc2 heqo1 heqe1 (by dsimp [m1]; omega) hm_inv1 hi_inv1 (fun u hu => by cases hu; exact svc_lt)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hrl, bind_ok, hli, bind_ok, hinc, bind_ok]
        exact ih fd2 meths1 origs1 imp1 ents1 req m1 (by dsimp [m1]; omega) (by dsimp [m1]; omega)
          hc2 heqo1 heqe1 (by dsimp [m1]; omega) hm_inv1 hi_inv1 hr_inv
  -- `read_methods_loop1`
  have hrm1 : ∀ (imp : Vec descriptor.register.ImportedEntry) (ents : Vec descriptor.register.diagnose.Place),
      ents.val.length = imp.val.length → (∀ e ∈ imp.val, SoundEntry e) →
      ∀ (rem : Nat) (fd : Vec descriptor.register.diagnose.Diagnostic)
        (meths : Vec descriptor.Method) (origs : Vec descriptor.register.diagnose.Place) (i : Std.Usize),
      i.val ≤ imp.val.length → rem = imp.val.length - i.val →
      fd.val.length ≤ 1000 → origs.val.length = meths.val.length →
      meths.val.length + rem ≤ 2 * 16777216 →
      (∀ x ∈ meths.val, Table.Short x.rpc.bytes.val ∧ SmallMethod x) →
      ∃ fd' meths' origs',
        iterate (fun (f, me, or_, j) => descriptor.register.diagnose.read_methods_loop1.body
          s ⟨own, knownT, p.logical⟩ imp ents f me or_ j) (rem + 1) (fd, meths, origs, i) = .ok (fd', meths', origs') ∧
        fd'.val.length ≤ 1000 ∧ origs'.val.length = meths'.val.length ∧
        meths'.val.length ≤ meths.val.length + rem ∧
        ∀ x ∈ meths'.val, Table.Short x.rpc.bytes.val ∧ SmallMethod x := by
    intro imp ents heqe hi_inv rem
    induction rem with
    | zero =>
      intro fd meths origs i hle hrem hcf heqo _ hm_inv
      rw [iterate]
      unfold descriptor.register.diagnose.read_methods_loop1.body
      have stop : ¬ i < alloc.vec.Vec.len imp := mt ShapeBound.below.mp (by omega)
      exact ⟨fd, meths, origs, by simp [stop], hcf, heqo, by omega, hm_inv⟩
    | succ rem ih =>
      intro fd meths origs i hle hrem hcf heqo hroom1 hm_inv
      rw [iterate]
      dsimp only
      unfold descriptor.register.diagnose.read_methods_loop1.body
      have hilt : i.val < imp.val.length := by omega
      have helt : i.val < ents.val.length := by omega
      have go : i < alloc.vec.Vec.len imp := ShapeBound.below.mpr hilt
      let ie := imp.val[i.val]
      have hie : SoundEntry ie := hi_inv ie (List.getElem_mem hilt)
      obtain ⟨rm, _, hrm, rfl, hrm_spec⟩ :=
        imported_method_gives s own knownT.resources p.logical (ReadImportsWith MethodReaders p own knownT.resources)
          false ie hie (hilaws ie hie.2.2)
      obtain ⟨meths1, origs1, fd1, hkp, hmlen1, heqo1, hc1, hm_inv1⟩ :=
        hkeep rm ents.val[i.val] meths origs fd (by omega) heqo hcf (fun m hm => by
          have hmean := (hrm_spec (.Ok m)).mpr hm.symm
          exact ⟨hspelled_short m (imported_method_stated hmean).1,
            imported_method_small hinputs hsizes hall' hie hmean⟩) hm_inv
      let i1 : Std.Usize := ⟨i.val + 1, by have := imp.bound; omega⟩
      have hinc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 := UScalar.add_eq_ok_iff.mpr rfl
      rw [ite_eq_left go, index_known (List.getElem?_eq_getElem helt), bind_ok,
        index_known (List.getElem?_eq_getElem hilt), bind_ok]
      dsimp only
      rw [alloc.vec.Vec.deref_eq, alloc.vec.Vec.deref_eq, hrm, bind_ok, place_clone, bind_ok, hkp, bind_ok, hinc, bind_ok]
      obtain ⟨fd', meths', origs', hrec, hc', heqo', hmlen', hm_inv'⟩ :=
        ih fd1 meths1 origs1 i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega) hc1 heqo1 (by omega) hm_inv1
      exact ⟨fd', meths', origs', hrec, hc', heqo', by omega, hm_inv'⟩
  -- Assemble `read_methods`
  unfold descriptor.register.diagnose.read_methods
  obtain ⟨fd1, meths1, origs1, imp1, ents1, req1, h0, hc1, heqo1, heqe1, hsum1, hm_inv1, hi_inv1, hr_inv1⟩ :=
    hrm0 ms.val.length found (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) none ⟨0, by decide⟩
      (Nat.zero_le _) (by simp) cap (by simp) (by simp) (by simpa using htotal_cost) (by simp) (by simp) (by simp)
  have h0' : descriptor.register.diagnose.read_methods_loop0 s places ms ⟨own, knownT, p.logical⟩
      found (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) none ⟨0, by decide⟩ =
      .ok (fd1, meths1, origs1, imp1, ents1, req1) :=
    iterate_mono h0 (by have := ms.bound; change ms.val.length + 1 ≤ UScalarTy.Usize.size; omega)
  obtain ⟨fd2, meths2, origs2, h1, hc2, heqo2, hmlen2, hm_inv2⟩ :=
    hrm1 imp1 ents1 heqe1 hi_inv1 imp1.val.length fd1 meths1 origs1 ⟨0, by decide⟩
      (Nat.zero_le _) (by simp) hc1 heqo1 (by omega) hm_inv1
  have h1' : descriptor.register.diagnose.read_methods_loop1 s ⟨own, knownT, p.logical⟩ fd1 meths1 origs1 imp1 ents1 ⟨0, by decide⟩ =
      .ok (fd2, meths2, origs2) :=
    iterate_mono h1 (by have := imp1.bound; change imp1.val.length + 1 ≤ UScalarTy.Usize.size; omega)
  dsimp only [s] at h0' h1'
  rw [h0', bind_ok]
  dsimp only
  rw [h1', bind_ok]
  dsimp only
  cases hreq : req1 with
  | none => exact ⟨meths2, origs2, fd2, rfl, hc2, by omega, hm_inv2⟩
  | some svc =>
    dsimp only
    have hsvc_lt : svc.val < s.services.val.length := hr_inv1 svc hreq
    unfold descriptor.register.diagnose.blame_omissions
    have himp_room : imp1.val.length + 1 < UScalarTy.Usize.size := by omega
    obtain ⟨r_imp, _, hr_imp, hv_imp, hsp_imp⟩ := implemented_gives imp1 (fun e he => (hi_inv1 e he).1) himp_room
    rw [alloc.vec.Vec.deref_eq, hr_imp, bind_ok]
    dsimp only
    cases hv_imp with
    | err => exact ⟨meths2, origs2, fd2, rfl, hc2, by omega, hm_inv2⟩
    | ok =>
      rename_i impVec
      have hnn := implemented_length ((hsp_imp _).mpr rfl)
      have hlr_room : impVec.val.length + ms.val.length + 1 < UScalarTy.Usize.size := by
        have := hvalid.1
        have : 2 * 16777216 + 16777216 + 1 < UScalarTy.Usize.size := by decide
        omega
      obtain ⟨lr, _, hlr, rfl, _⟩ := longrunning_gives s ms impVec (fun m hm => (hvalid.2 m hm).1) hlr_room
      obtain ⟨rc, _, hrc, rfl, _⟩ := completeness_gives s hpaths lr imp1
      dsimp only [s] at hlr hrc
      rw [hlr, bind_ok, alloc.vec.Vec.deref_eq, hrc, bind_ok]
      cases rc with
      | Ok _ => exact ⟨meths2, origs2, fd2, rfl, hc2, by omega, hm_inv2⟩
      | Err err =>
        obtain ⟨pl, hpl, _⟩ := declaration_place_total ready.linked.toLinked hps svc hsvc_lt
        obtain ⟨fd3, hadd, hc3, _, _⟩ := add_total fd2 err pl hc2
        exact ⟨meths2, origs2, fd3, by dsimp only; rw [hpl, bind_ok, hadd, bind_ok], hc3, by omega, hm_inv2⟩

private theorem find_faults_total {bytes : Slice Std.U8} {tags : descriptor.extensions.AuthzExtensions}
    {raw : descriptor.schema.Schema} (decl : Declares bytes tags (.Ok raw))
    (pkg : Str) (a : descriptor.extensions.Annotators)
    (linked : Ready { raw with extension_package := pkg, core_client := false, annotators := a })
    (fits : FitsPackage { raw with extension_package := pkg, core_client := false, annotators := a })
    {places : descriptor.register.diagnose.Places}
    (hpm : places.messages.val.length = raw.messages.val.length)
    (hps : places.services.val.length = raw.services.val.length)
    (selected : Std.Usize) (hsel : selected.val < raw.services.val.length) :
    ∃ out, descriptor.register.diagnose.find_faults
        { raw with extension_package := pkg, core_client := false, annotators := a } places selected (alloc.vec.Vec.new _) = .ok out ∧
      out.val.length ≤ 1000 := by
  let s : descriptor.schema.Schema := { raw with extension_package := pkg, core_client := false, annotators := a }
  have hvalid : ValidMessageNames s := fun m hm => declares_msg_names decl m hm
  obtain ⟨hsmall_fields, hfit_opts⟩ := declared_guard_bounds decl
  have hfile_sel : s.services.val[selected.val].file.val < s.files.val.length :=
    linked.service_file _ (List.getElem_mem hsel)
  unfold descriptor.register.diagnose.find_faults
  obtain ⟨found1, hfound1, hcap1, _⟩ := blame_service_total linked fits hvalid hpm hps selected hsel (alloc.vec.Vec.new _) (by simp)
  obtain ⟨r_opts, _, hr_opts, rfl, hopts_spec⟩ := service_options_give linked fits hfile_sel
  obtain ⟨r_loc, _, hr_loc, rfl, hloc_spec⟩ := local_gives' linked s.files.val[s.services.val[selected.val].file.val].package
  dsimp only [s] at hr_opts hr_loc hfile_sel
  rw [hfound1, bind_ok, index_known (List.getElem?_eq_getElem hsel), bind_ok,
    index_known (List.getElem?_eq_getElem hfile_sel), bind_ok, hr_opts, bind_ok, hr_loc, bind_ok]
  cases r_opts with
  | Err _ => exact ⟨found1, rfl, hcap1⟩
  | Ok options =>
    cases r_loc with
    | Err _ => exact ⟨found1, rfl, hcap1⟩
    | Ok resources =>
      have hopts : ServiceDeclares s s.services.val[selected.val] (.Ok options) := (hopts_spec _).mpr rfl
      have hloc : LocalResources s s.files.val[s.services.val[selected.val].file.val].package (.Ok resources) := (hloc_spec _).mpr rfl
      obtain ⟨r_api, _, hr_api, rfl, hapi_spec⟩ := of_iff (AuthzProof.Service.api_name_total _ _) (AuthzProof.Service.api_name _ _)
      dsimp only
      rw [textClone, bind_ok, alloc.vec.Vec.deref_eq, hr_api, bind_ok]
      cases r_api with
      | Err _ => exact ⟨found1, rfl, hcap1⟩
      | Ok logical =>
        have hlogical : AuthzProof.Service.ApiNameResult resources.val options.api (.Ok logical) := (hapi_spec _).mpr rfl
        have hapi_short := api_short hloc hlogical
        let p : Selection := ⟨s, selected, s.files.val[s.services.val[selected.val].file.val].package, options, resources, logical⟩
        have hfm : ∃ members found2,
            descriptor.register.diagnose.find_members s places (selected, options, p.package, resources) logical found1 = .ok (members, found2) ∧
            found2.val.length ≤ 1000 ∧ (found2.val = [] → Members p (.Ok members)) := by
          unfold descriptor.register.diagnose.find_members
          dsimp only
          have hrcopy : alloc.vec.CloneVec.clone descriptor.Resource.Insts.CoreCloneClone resources = .ok resources :=
            alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun r _ => CatalogReady.resource_same r)
          have h1small : 1 < UScalarTy.Usize.size := by decide
          have hmpush : alloc.vec.Vec.push (alloc.vec.Vec.new _) (selected, options, p.package, resources) =
              .ok ⟨[(selected, options, p.package, resources)], by simp; omega⟩ :=
            alloc.vec.Vec.push_of_lt _ _ (by simp; omega)
          rw [textClone, bind_ok, hrcopy, bind_ok, hmpush, bind_ok]
          cases hlog : logical with
          | none =>
            refine ⟨⟨[(selected, options, p.package, resources)], by simp; omega⟩, found1, rfl, hcap1, fun _ => ?_⟩
            refine ⟨⟨[(selected, options, p.package, resources)], by simp; omega⟩, rfl, ?_⟩
            dsimp only [p]; rw [hlog]; exact rfl
          | some target =>
            have hswide : s.services.val.length + 2 < UScalarTy.Usize.size := by
              have : s.services.val.length ≤ 1099511627776 := linked.wide.services
              have : 1099511627776 + 2 < UScalarTy.Usize.size := by decide
              omega
            have hmloop : ∀ (rem : Nat) (fd : Vec descriptor.register.diagnose.Diagnostic)
                (ms : Vec Member) (i : Std.Usize),
                i.val ≤ s.services.val.length → rem = s.services.val.length - i.val →
                fd.val.length ≤ 1000 → ms.val.length ≤ i.val + 1 →
                ∃ ms' fd', iterate (fun (fd1, ms1, j) => descriptor.register.diagnose.find_members_loop.body
                    s places target selected p.package resources fd1 ms1 j) (rem + 1) (fd, ms, i) = .ok (ms', fd') ∧
                  fd'.val.length ≤ 1000 ∧
                  (fd'.val = [] → fd.val = [] ∧ MembersFrom p target i.val ms (.Ok ms')) := by
              intro rem
              induction rem with
              | zero =>
                intro fd ms i hle hrem hc _
                rw [iterate]
                unfold descriptor.register.diagnose.find_members_loop.body
                have stop : ¬ i < alloc.vec.Vec.len s.services := mt ShapeBound.below.mp (by omega)
                refine ⟨ms, fd, by simp [stop], hc, fun h => ⟨h, ?_⟩⟩
                have heq : i.val = s.services.val.length := by omega
                rw [heq]; exact .last
              | succ rem ih =>
                intro fd ms i hle hrem hc hmslen
                rw [iterate]
                unfold descriptor.register.diagnose.find_members_loop.body
                have hilt : i.val < s.services.val.length := by omega
                have go : i < alloc.vec.Vec.len s.services := ShapeBound.below.mpr hilt
                simp only [go, ↓reduceIte]
                let i1 : Std.Usize := ⟨i.val + 1, by omega⟩
                have hinc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 := UScalar.add_eq_ok_iff.mpr rfl
                by_cases hne : i != selected
                · simp only [hne, ↓reduceIte, alloc.vec.Vec.deref_eq]
                  have hne' : i ≠ selected := bne_iff_ne.mp hne
                  obtain ⟨res, _, hpush, hview, hspec⟩ := sibling_gives p linked fits target ms i hilt (by omega)
                  rw [hpush, bind_ok]
                  cases hview with
                  | ok =>
                    rename_i ms1
                    have hsp : Sibling p target ms i (.Ok ms1) := (hspec _).mpr rfl
                    have hlen' : ms1.val.length ≤ ms.val.length + 1 := sibling_growth hsp
                    obtain ⟨ms', fd', hrec, hcf, hgone⟩ := ih fd ms1 i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega)
                      hc (by dsimp [i1]; omega)
                    refine ⟨ms', fd', by rw [hinc, bind_ok]; exact hrec, hcf, fun hfe => ?_⟩
                    obtain ⟨hf0, htail⟩ := hgone hfe
                    exact ⟨hf0, .next hilt (.inr ⟨hne', hsp⟩) htail⟩
                  | err =>
                    rename_i e ms1
                    dsimp only
                    obtain ⟨fd2, hfd2, hc2, hle2⟩ := blame_service_total linked fits hvalid hpm hps i hilt fd hc
                    rw [hfd2, bind_ok]
                    have hsame_ms : ms1 = ms := push_sibling_err_same hpush
                    by_cases hsame : alloc.vec.Vec.len fd2 = alloc.vec.Vec.len fd
                    · obtain ⟨pl, hpl, _⟩ := declaration_place_total linked.toLinked hps i hilt
                      obtain ⟨fd3, hadd, hc3, hne3, _⟩ := add_total fd2 e pl hc2
                      obtain ⟨ms', fd', hrec, hcf, hgone⟩ := ih fd3 ms1 i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega)
                        hc3 (by rw [hsame_ms]; dsimp [i1]; omega)
                      refine ⟨ms', fd', ?_, hcf, fun hfe => (hne3 (hgone hfe).1).elim⟩
                      rw [ite_eq_left hsame, hpl, bind_ok, hadd, bind_ok, bind_ok, hinc, bind_ok]
                      exact hrec
                    · have hgt : fd.val.length < fd2.val.length := by
                        have : fd2.val.length ≠ fd.val.length := fun eq => hsame (UScalar.val_inj (by simpa using eq))
                        omega
                      have hne2 : fd2.val ≠ [] := fun h => by rw [h] at hgt; simp at hgt
                      obtain ⟨ms', fd', hrec, hcf, hgone⟩ := ih fd2 ms1 i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega)
                        hc2 (by rw [hsame_ms]; dsimp [i1]; omega)
                      refine ⟨ms', fd', ?_, hcf, fun hfe => (hne2 (hgone hfe).1).elim⟩
                      rw [ite_eq_right hsame, bind_ok, bind_ok, hinc, bind_ok]
                      exact hrec
                · simp only [hne, Bool.false_eq_true, ↓reduceIte, hinc, bind_ok]
                  have heq : i = selected := by simpa [bne] using hne
                  obtain ⟨ms', fd', hrec, hcf, hgone⟩ := ih fd ms i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega)
                    hc (by dsimp [i1]; omega)
                  refine ⟨ms', fd', hrec, hcf, fun hfe => ?_⟩
                  obtain ⟨hf0, htail⟩ := hgone hfe
                  exact ⟨hf0, .next hilt (.inl ⟨heq, rfl⟩) htail⟩
            obtain ⟨ms', fd', hrec, hcf, hgone⟩ := hmloop s.services.val.length found1
              ⟨[(selected, options, p.package, resources)], by simp; omega⟩ ⟨0, by decide⟩
              (Nat.zero_le _) (by simp) hcap1 (by simp)
            refine ⟨ms', fd', iterate_mono hrec (by change s.services.val.length + 1 ≤ UScalarTy.Usize.size; omega), hcf, fun hfe => ?_⟩
            refine ⟨⟨[(selected, options, p.package, resources)], by simp; omega⟩, rfl, ?_⟩
            have h2 := (hgone hfe).2
            dsimp only [p] at h2 ⊢
            rw [hlog] at h2 ⊢
            exact h2
        obtain ⟨members, found2, hfm_run, hcap2, hmembers_ok⟩ := hfm
        dsimp only [p, s] at hfm_run
        dsimp only
        rw [textClone, bind_ok, hfm_run, bind_ok]
        have hempty2 : alloc.vec.Vec.is_empty found2 = .ok (decide (found2.val = [])) := by
          unfold alloc.vec.Vec.is_empty; by_cases h : found2.val = [] <;> simp [h]
        rw [hempty2, bind_ok]
        by_cases hf2 : found2.val = []
        · simp only [hf2, decide_true, ↓reduceIte, alloc.vec.Vec.deref_eq]
          have hm_spec : Members p (.Ok members) := hmembers_ok hf2
          obtain ⟨mcount, mfacts⟩ := members_limits (p := p) (List.getElem?_eq_getElem hsel) hopts hloc hm_spec
          have mfew : members.val.length ≤ 1099511627776 := Nat.le_trans mcount linked.wide.services
          have msmall : Limited members.val := fun m h => (mfacts m h).1
          obtain ⟨r_comb, _, hr_comb, rfl, hcomb_spec⟩ := combine_gives members mfew msmall
          rw [hr_comb, bind_ok]
          cases r_comb with
          | Err _ => exact ⟨found2, rfl, hcap2⟩
          | Ok resources1 =>
            have hcombined : Combined members (.Ok resources1) := (hcomb_spec _).mpr rfl
            have hbound := Nat.le_trans (combined_limit msmall hcombined) (Nat.mul_le_mul_left 2048 mfew)
            have hextent := SchemaTotalBound.declared_budget decl
            have hfields : SchemaTotalBound.schemaFields s ≤ 16777216 :=
              Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hextent.2.2.2.2 hextent.2.2.2.1)
            have hwrites : ∀ k, Gathers s resources1 (.Ok k) → ∀ r ∈ k.resources.val, ShapeInput s r := fun k got r hr =>
              ⟨linked, fits, (available_sizes linked (combined_sizes (member_sources (p := p) hloc hm_spec) hcombined) got r hr).2.2.1, hfit_opts⟩
            obtain ⟨r_avail, _, hr_avail, rfl, hav_spec⟩ := available_gives linked resources1 hbound hfields hwrites
            dsimp only
            rw [alloc.vec.Vec.deref_eq] at hr_avail
            rw [hr_avail, bind_ok]
            cases r_avail with
            | Err _ => exact ⟨found2, rfl, hcap2⟩
            | Ok available =>
              have hav : AvailableResources s resources1 (.Ok available) := (hav_spec _).mpr rfl
              have hroom := gathered_room linked hbound hav.gathers
              obtain ⟨found3, hbg, hcap3⟩ := blame_guards_total decl pkg a linked fits hpm available.resources hroom found2 hcap2
              dsimp only
              rw [hbg, bind_ok]
              have hempty3 : alloc.vec.Vec.is_empty found3 = .ok (decide (found3.val = [])) := by
                unfold alloc.vec.Vec.is_empty; by_cases h : found3.val = [] <;> simp [h]
              rw [hempty3, bind_ok]
              by_cases hf3 : found3.val = []
              · simp only [hf3, decide_true, ↓reduceIte]
                have hready : ReadyForMethods p members resources1 available.resources :=
                  ⟨linked, fits, hm_spec, mcount, mfacts, hcombined, available, hav, rfl⟩
                obtain ⟨methods, origins, found4, hrm, hcap4, hmlen4, hminv4⟩ :=
                  read_methods_total decl pkg a p members resources1 available rfl hloc hlogical hready hps found3 hcap3
                dsimp only [p, s] at hrm
                rw [hrm, bind_ok]
                have hempty4 : alloc.vec.Vec.is_empty found4 = .ok (decide (found4.val = [])) := by
                  unfold alloc.vec.Vec.is_empty; by_cases h : found4.val = [] <;> simp [h]
                rw [hempty4, bind_ok]
                by_cases hf4 : found4.val = []
                · simp only [hf4, decide_true, ↓reduceIte]
                  have hown_le : resources1.val.length ≤ 2048 * 16777216 := by
                    obtain ⟨hsrv_cnt, _⟩ := declared_service_bounds decl
                    have hmc : members.val.length ≤ 16777216 := Nat.le_trans mcount hsrv_cnt
                    exact Nat.le_trans (combined_limit msmall hcombined) (Nat.mul_le_mul_left 2048 hmc)
                  exact blame_uses_total ⟨resources1, available, logical⟩ methods origins found4 hcap4
                    hmlen4 (fun m hm => (hminv4 m hm).1) (fun m hm => (hminv4 m hm).2) hown_le hapi_short
                · exact ⟨found4, by simp [hf4], hcap4⟩
              · exact ⟨found3, by simp [hf3], hcap3⟩
        · exact ⟨found2, by simp [hf2], hcap2⟩

/-- `diagnose::explain` always terminates and emits at least one diagnostic. -/
theorem explain_total (bytes : Slice Std.U8) (service : Str)
    (tags : descriptor.extensions.AuthzExtensions) (error : descriptor.RegistrationError) :
    ∃ ds, descriptor.register.diagnose.explain bytes service tags error = .ok ds ∧ ds.val ≠ [] := by
  unfold descriptor.register.diagnose.explain
  obtain ⟨r_dec, _, hr_dec, rfl, hdec_spec⟩ := decode_gives bytes tags
  rw [hr_dec, bind_ok]
  cases r_dec with
  | Err _ => exact unreadable_total bytes tags error
  | Ok raw =>
    have hdecl : Declares bytes tags (.Ok raw) := (hdec_spec _).mpr rfl
    have hinit := declared_linked hdecl
    obtain ⟨o_sel, ho_sel, hsel_spec⟩ := CatalogInterpret.service_index_meaning raw service
    dsimp only
    rw [ho_sel, bind_ok]
    cases o_sel with
    | none => exact everywhere_total error
    | some selected =>
      obtain ⟨hsel_lt, _, _⟩ := hsel_spec
      have hcc : raw.core_client = false := by
        obtain ⟨_, _, hset⟩ := Then.ok hdecl
        have hkeep : ∀ (fs : List wire.Field) (s : descriptor.schema.Schema) (res : Ans descriptor.schema.Schema),
            s.core_client = false → Goes SetField Settle s fs res → res = .Ok raw → raw.core_client = false := by
          intro fs; induction fs with
          | nil =>
            intro s res h0 g he
            cases g with
            | nil hs => cases he; obtain ⟨_, _, _, eq⟩ := settle_ok hs; cases eq; exact h0
          | cons f fs ih =>
            intro s res h0 g he
            cases g with
            | err => cases he
            | on step rest =>
              have hstep_cc : ∀ {s'}, SetField s f (.Ok s') → s'.core_client = false := by
                intro s' hs
                unfold SetField at hs
                cases hv : f.value with
                | Bytes bs =>
                  rw [hv] at hs
                  rcases hs with ⟨_, hfile⟩ | ⟨_, hs⟩
                  · have hfcc : ∀ {s s' bs}, FileDecl s bs (.Ok s') → s.core_client = false → s'.core_client = false := by
                      intro s s' bs hf hc
                      obtain ⟨_, _, hf⟩ := Then.ok hf
                      obtain ⟨_, _, hf⟩ := Then.ok hf
                      rcases hf with ⟨_, hf⟩ | ⟨_, hf⟩
                      · obtain ⟨_, _, _, _, eq⟩ := Then.ok hf; cases eq; exact hc
                      obtain ⟨_, _, hf⟩ := Then.ok hf
                      obtain ⟨_, _, hf⟩ := Then.ok hf
                      obtain ⟨_, types, hf⟩ := Then.ok hf
                      obtain ⟨_, svcs, _, _, eq⟩ := Then.ok hf; cases eq
                      have he' : ∀ {p b r t s s'}, Enums p b r t s (.Ok s') → s.core_client = false → s'.core_client = false := by
                        intro p b r t s s' h h0; obtain ⟨_, _, h⟩ := Then.ok h
                        refine Goes.keeps (fun _ u => u.core_client = false) (fun _ _ _ _ inv h => ?_) h0 h
                        obtain ⟨_, _, _, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h
                        obtain ⟨_, _, _, _, eq⟩ := Then.ok h; cases eq; exact inv
                      have hx : ∀ {file parent b p r t s s'}, Extensions file parent b p r t s (.Ok s') → s.core_client = false → s'.core_client = false := by
                        intro file parent b p r t s s' h h0; obtain ⟨_, _, h⟩ := Then.ok h
                        refine Goes.keeps (fun _ u => u.core_client = false) (fun _ _ _ _ inv h => ?_) h0 h
                        obtain ⟨_, _, _, _, h⟩ := Then.ok h; obtain ⟨_, _, _, _, eq⟩ := Then.ok h; cases eq; exact inv
                      have hs : ∀ {file p r s s'}, Services file p r s (.Ok s') → s.core_client = false → s'.core_client = false := by
                        intro file p r s s' h h0; obtain ⟨_, _, h⟩ := Then.ok h
                        refine Goes.keeps (fun _ u => u.core_client = false) (fun _ _ _ _ inv h => ?_) h0 h
                        obtain ⟨_, _, _, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, _, _, eq⟩ := Then.ok h; cases eq; exact inv
                      have hlv : ∀ {file b p d s ds o}, Levels file b p d s ds o → s.core_client = false → ∀ s', o = .Ok s' → s'.core_client = false := by
                        intro file b p d s ds o h; induction h with
                        | nil => intro h0 _ eq; cases eq; exact h0
                        | err => intro _ _ eq; cases eq
                        | next h1 _ ih =>
                          intro h0 s' eq
                          have h1' : _ := Goes.keeps (fun _ t => t.1.core_client = false) (fun _ _ _ _ inv step => by
                            rcases step with ⟨_, bad⟩ | ⟨_, step⟩
                            · cases bad
                            obtain ⟨_, _, _, _, step⟩ := Then.ok step; obtain ⟨_, _, step⟩ := Then.ok step
                            obtain ⟨_, _, step⟩ := Then.ok step; obtain ⟨_, _, step⟩ := Then.ok step
                            obtain ⟨_, _, step⟩ := Then.ok step; obtain ⟨_, en, step⟩ := Then.ok step
                            obtain ⟨_, ex, _, _, eq⟩ := Then.ok step; cases eq; dsimp only; exact hx ex (he' en inv)) h0 h1
                          exact ih h1' s' eq
                      obtain ⟨_, en, types⟩ := Then.ok types
                      obtain ⟨_, ex, types⟩ := Then.ok types
                      obtain ⟨_, _, lvs⟩ := Then.ok types
                      dsimp only
                      exact hs svcs (hlv lvs (hx ex (he' en hc)) _ rfl)
                    exact hfcc hfile h0
                  · cases hs; exact h0
                | _ => rw [hv] at hs; cases hs; exact h0
              exact ih _ _ (hstep_cc step) rest he
        exact hkeep _ _ _ rfl hset rfl
      dsimp only
      unfold descriptor.extensions.Schema.configure
      obtain ⟨r_pkg, _, hr_pkg, rfl, hpkg_spec⟩ := owner_gives (s := raw) hinit
      rw [hr_pkg, bind_ok]
      cases r_pkg with
      | Err _ =>
        dsimp only [core.result.Result.Insts.CoreOpsTry.branch]
        rw [bind_ok]
        dsimp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, pure]
        rw [bind_ok, bind_ok, bind_ok]
        exact everywhere_total error
      | Ok pkg =>
        have hpkg : Owner raw raw.extensions.val (.Ok pkg) := (hpkg_spec _).mpr rfl
        have hplain : Linked { raw with extension_package := pkg, core_client := false } :=
          configure_linked hinit pkg false raw.annotators
        have hfits : FitsPackage { raw with extension_package := pkg, core_client := false } :=
          owner_size hinit hpkg
        have hplain_eq : ({ raw with extension_package := pkg } : descriptor.schema.Schema) =
            { raw with extension_package := pkg, core_client := false } := by
          cases raw; simp at hcc; subst hcc; rfl
        dsimp only [core.result.Result.Insts.CoreOpsTry.branch]
        rw [bind_ok]
        dsimp only
        rw [hplain_eq]
        obtain ⟨r_fam, _, hr_fam, rfl, _⟩ := family_gives hplain hfits
        rw [hr_fam, bind_ok]
        cases r_fam with
        | Err _ =>
          dsimp only [core.result.Result.Insts.CoreOpsTry.branch]
          rw [bind_ok]
          dsimp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, pure]
          rw [bind_ok, bind_ok, bind_ok]
          exact everywhere_total error
        | Ok u =>
          cases u
          dsimp only [core.result.Result.Insts.CoreOpsTry.branch]
          rw [bind_ok]
          dsimp only
          obtain ⟨a, ha_run, hlinked, _⟩ := annotated_known hplain hfits
          rw [ha_run, bind_ok, bind_ok]
          dsimp only
          have hfin_eq : ({ raw with extension_package := pkg, annotators := a } : descriptor.schema.Schema) =
              { raw with extension_package := pkg, core_client := false, annotators := a } := by
            cases raw; simp at hcc; subst hcc; rfl
          rw [hfin_eq]
          obtain ⟨places, hplaces, hpm, hps⟩ := places_of_total hlinked.toLinked (fun m hm => declares_msg_names hdecl m hm)
          obtain ⟨found, hfound, hcap⟩ := find_faults_total hdecl pkg a hlinked hfits hpm hps selected hsel_lt
          obtain ⟨b, hb, hbm⟩ := mentions_total found error
          rw [hplaces, bind_ok, hfound, bind_ok, alloc.vec.Vec.deref_eq, hb, bind_ok]
          cases b with
          | true => exact ⟨found, rfl, hbm rfl⟩
          | false =>
            obtain ⟨pl, hpl, _⟩ := declaration_place_total hlinked.toLinked hps selected hsel_lt
            obtain ⟨out, hadd, _, hne, _⟩ := add_total found error pl hcap
            exact ⟨out, by rw [hpl, bind_ok, hadd]; rfl, hne⟩

/-- **§4.2. `Catalog::diagnose` agrees with `Catalog::interpret_with` and never returns an empty diagnostic list.** -/
theorem diagnose_exact (i : Installation) : Chain.Diagnosed i := by
  unfold Chain.Diagnosed descriptor.register.diagnose.Catalog.diagnose
  obtain ⟨r, _, hr, rfl, hspec⟩ := catalog_gives i.bytes i.service i.extensions false false
  have hr' : descriptor.register.Catalog.interpret_with i.bytes i.service i.extensions = .ok r := hr
  rw [hr', bind_ok]
  cases r with
  | Ok cat =>
    refine ⟨.Ok cat, rfl, fun c => ?_, fun ds h => by cases h⟩
    have hiff := hspec (.Ok c)
    exact ⟨fun h => (by cases h; exact hiff.mpr rfl),
      fun h => congrArg core.result.Result.Ok (core.result.Result.Ok.inj (hiff.mp h)).symm⟩
  | Err err =>
    obtain ⟨ds, hds, hne⟩ := explain_total i.bytes i.service i.extensions err
    refine ⟨.Err ds, by dsimp only; rw [hds, bind_ok], fun c => ?_, fun ds' h => by cases h; exact hne⟩
    have hiff := hspec (.Ok c)
    exact ⟨fun h => (by cases h), fun h => (by have heq := hiff.mp h; cases heq)⟩

#print axioms diagnose_exact
end AuthzProof.DiagnoseLaws

