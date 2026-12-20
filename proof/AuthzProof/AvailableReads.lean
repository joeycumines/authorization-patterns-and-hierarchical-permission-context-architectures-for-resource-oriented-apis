module
public import AuthzProof.CombineReads

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter (Iter)
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

theorem has_type (rs : Vec Resource) (t : Text) :
    ∃ b, descriptor.register.has_resource_type rs t = .ok b ∧
      (b = true ↔ ∃ r ∈ rs.val, r.resource_type = t) := by
  refine Scan.any (descriptor.register.has_resource_type_loop.body t)
    (fun r => r.resource_type = t) rfl (fun r _ => ?_) rs.val
  by_cases h : r.resource_type = t
  · exact .inl ⟨h, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, textEquality _ _, ite_eq_left (decide_eq_true h)⟩⟩⟩
  · exact .inr ⟨h, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, textEquality _ _, ite_eq_right (mt of_decide_eq_true h)⟩⟩⟩

theorem offer_length {t rs v w} (h : Offer t rs v (.Ok w)) :
    w.val.length ≤ rs.val.length + 1 := by
  obtain ⟨a, _, h⟩ := h
  cases a with
  | Err => cases h; omega
  | Ok =>
    rcases h with ⟨_, e⟩ | ⟨_, _, eq, e⟩
    · cases e; omega
    · cases e; simp [eq]

/-- Optional declarations can fail to parse without invalidating the API.
Both message options and file definitions keep the first readable type. -/
theorem offer_turn {α γ : Type} {V : γ → Ans (Vec Resource) → Prop} {xs : List α}
    (t : Text) (rs : Vec Resource) {v : Record} (fit : Fit v)
    (room : rs.val.length + 1 < UScalarTy.Usize.size) :
    Gives (Turned V xs) (do
      let r ← descriptor.geometry.Resource.read_optional t v false
      match r with
      | .Ok resource =>
        let b ← descriptor.register.has_resource_type rs resource.resource_type
        if b then .ok (.cont (⟨xs⟩, rs))
        else
          let w ← alloc.vec.Vec.push rs resource
          .ok (.cont (⟨xs⟩, w))
      | .Err _ => .ok (.cont (⟨xs⟩, rs))) (Offer t rs v) := by
  obtain ⟨a, _, run, rfl, uniq⟩ := resource_gives t fit false
  unfold Offer
  conv => arg 3; ext; simp only [uniq, exists_eq_left]
  rw [run, bind_ok]
  cases a with
  | Err => exact ret .on
  | Ok r =>
    exact pick_test (has_type rs r.resource_type) (fun _ => ret .on)
      (fun _ => push_gives room fun _ _ => ret .on)

theorem message_length {s rs m w} (h : MessageResource s rs m (.Ok w)) :
    w.val.length ≤ rs.val.length + 1 := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨v, _, h⟩ := Then.ok h
  cases v with
  | none => cases h; omega
  | some => exact offer_length h

theorem messages_give {s : Schema} (linked : Linked s) (own : Vec Resource)
    (room : own.val.length + s.messages.val.length < UScalarTy.Usize.size) :
    Gives Settled (descriptor.register.Schema.add_message_resources s own)
      (Goes (MessageResource s) Ok own s.messages.val) := by
  refine known rfl (each (body := fun x => descriptor.register.Schema.add_message_resources_loop.body
    s.files s.messages s.enums s.services s.extensions x.1 x.2)
    (fun xs rs => (∀ m ∈ xs, m.file.val < s.files.val.length) ∧
      rs.val.length + xs.length < UScalarTy.Usize.size)
    (fun _ _ => known rfl (ret (.done .ok))) (fun m ms rs inv => ⟨?_, ?_⟩)
    s.messages.val _ ⟨linked.placed.messages, room⟩)
  · have placed := inv.1 m (by simp)
    have here := List.getElem?_eq_getElem placed
    refine within_gives here ?_
    unfold ResourceOption
    rw [message_options_word, resource_descriptor_word]
    refine known rfl (known rfl (known rfl (tries (annotation_gives linked here _ _ _ _)
      (fun v hv => ?_) (fun _ => ⟨_, rfl, .err .err⟩))))
    cases v with
    | none => exact ret .on
    | some => exact offer_turn m.name rs (annotation_fit hv) (by have := inv.2; simp only [List.length_cons] at this; omega)
  · intro w st
    have := message_length st
    simp only [List.length_cons] at inv
    exact ⟨fun a ha => inv.1 a (by simp [ha]), by omega⟩

section
variable {s : Schema} {f : descriptor.schema.File} {seen : Vec Text}
local notation "Probe" => descriptor.register.Schema.file_resource_definitions_loop.body

private theorem probe {x : descriptor.schema.Extension} (xs : List descriptor.schema.Extension)
    (b : Bool) (placed : x.file.val < s.files.val.length)
    (vis : ∀ n, n ∈ seen.val ↔ Visible s.files.val f n) :
    ∃ c, Probe s.files seen ⟨x :: xs⟩ b = .ok (.cont (⟨xs⟩, c)) ∧
      (c = true ↔ b = true ∨ DefinesResources s f x) := by
  have here := List.getElem?_eq_getElem placed
  obtain ⟨found, run, spec⟩ := CatalogInterpret.contains_exact seen s.files.val[x.file.val].name
  have kind : x.field.kind.val = 11 ↔ x.field.kind = (⟨11, by decide⟩ : Std.U8) := by
    constructor
    · generalize x.field.kind = k; cases k; intro h; cases h; rfl
    · intro h; rw [h]
  have rule : DefinesResources s f x ↔
      x.field.number = ⟨1053, by decide⟩ ∧ x.target.val = ascii "google.protobuf.FileOptions" ∧
      x.field.kind = ⟨11, by decide⟩ ∧ x.field.repeated = true ∧
      (∃ t, x.field.type_name = some t ∧ t.val = ascii "google.api.ResourceDescriptor") ∧ found = true := by
    simp only [DefinesResources, Extends, kind, here, Option.some.injEq, exists_eq_left', spec, vis, and_assoc]
  rw [rule, file_options_word, resource_descriptor_word]
  unfold descriptor.register.Schema.file_resource_definitions_loop.body
  rw [show core.slice.iter.IteratorSliceIter.next (⟨x :: xs⟩ : Iter _) = .ok (some x, ⟨xs⟩) from rfl, bind_ok]
  simp only [lift, bind_ok, AuthzProof.textIs, Array.to_slice, Array.make, decide_eq_true_eq,
    index_known here, alloc.vec.Vec.deref, run]
  split <;> rename_i num
  · split <;> rename_i target
    · split <;> rename_i k
      · split <;> rename_i rep
        · cases ty : x.field.type_name with
          | none => exact ⟨_, rfl, by simp⟩
          | some t =>
            simp only []
            split <;> rename_i name
            · cases found <;> exact ⟨_, rfl, by simp [num, target, k, rep, name]⟩
            · exact ⟨_, rfl, by simp [name]⟩
        · exact ⟨_, rfl, by simp [rep]⟩
      · exact ⟨_, rfl, by simp [k]⟩
    · exact ⟨_, rfl, by simp [target]⟩
  · exact ⟨_, rfl, by simp [num]⟩

private theorem probe_all (vis : ∀ n, n ∈ seen.val ↔ Visible s.files.val f n)
    (xs : List descriptor.schema.Extension) (b : Bool)
    (placed : ∀ x ∈ xs, x.file.val < s.files.val.length) :
    ∃ c, iterate (fun z => Probe s.files seen z.1 z.2) (xs.length + 1) (⟨xs⟩, b) = .ok c ∧
      (c = true ↔ b = true ∨ ∃ x ∈ xs, DefinesResources s f x) := by
  induction xs generalizing b with
  | nil => exact ⟨b, rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨d, step, found⟩ := probe xs b (placed x (by simp)) vis
    obtain ⟨c, run, spec⟩ := ih d (fun y h => placed y (by simp [h]))
    exact ⟨c, by rw [List.length_cons, iterate, step]; exact run, by simp [spec, found, or_assoc]⟩

private theorem extension_number (es : Vec descriptor.schema.Extension) (n : Std.U32) :
    ∃ b, descriptor.register.has_extension_number es n = .ok b ∧
      (b = true ↔ ∃ x ∈ es.val, x.field.number = n) := by
  refine Scan.any (descriptor.register.has_extension_number_loop.body n)
    (fun x => x.field.number = n) rfl (fun x _ => ?_) es.val
  by_cases h : x.field.number = n
  · exact .inl ⟨h, on_ok.mpr ⟨_, rfl, ite_eq_left h⟩⟩
  · exact .inr ⟨h, on_ok.mpr ⟨_, rfl, ite_eq_right h⟩⟩

theorem definitions_give (linked : Linked s) {i : Std.Usize} (here : s.files.val[i.val]? = some f) :
    Gives Eq (descriptor.register.Schema.file_resource_definitions s i) (FileDefinitions s f) := by
  obtain ⟨v, run, vis⟩ := visible_known linked here
  obtain ⟨b, scan, spec⟩ := probe_all vis s.extensions.val false linked.placed.extensions
  have scan' : descriptor.register.Schema.file_resource_definitions_loop ⟨s.extensions.val⟩ s.files v false = .ok b := scan
  unfold descriptor.register.Schema.file_resource_definitions FileDefinitions
  simp only [run, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  refine known rfl (known scan' (pick_iff (by simpa using spec) (fun yes => ?_) fun _ => ret rfl))
  obtain ⟨x, mem, decl⟩ := yes
  obtain ⟨a, run', num⟩ := extension_number s.extensions x.field.number
  have eq := num.mpr ⟨x, mem, rfl⟩
  rw [eq, decl.1.1] at run'
  refine known run' ?_
  simp only [↓reduceIte, index_known here, bind_ok]
  exact kids_gives f.options (tag 1053)


theorem offer_ok {t rs v o} (h : Offer t rs v o) :
    ∃ s, o = .Ok s ∧ (s = rs ∨ ∃ r, s.val = rs.val ++ [r]) := by
  obtain ⟨a, _, h⟩ := h
  cases a with
  | Err =>
    refine ⟨_, h, .inl rfl⟩
  | Ok r =>
    rcases h with ⟨_, h⟩ | ⟨_, rest⟩
    · exact ⟨_, h, .inl rfl⟩
    · rcases rest with ⟨w, rest⟩
      rcases rest with ⟨hw, h⟩
      exact ⟨w, h, .inr ⟨r, hw⟩⟩

theorem goes_ok {step : σ → α → Ans σ → Prop} {s xs o}
    (st : ∀ s x o, step s x o → ∃ s', o = .Ok s')
    (h : Goes step Ok s xs o) : ∃ t, o = .Ok t := by
  induction h with
  | nil h => exact ⟨_, h⟩
  | err h => obtain ⟨_, e⟩ := st _ _ _ h; cases e
  | on _ _ ih => exact ih

theorem offers_give (empty : Text) (rs : Vec Resource) (xs : List Record)
    (fit : ∀ x ∈ xs, Fit x) (room : rs.val.length + xs.length < UScalarTy.Usize.size) :
    Gives (fun c r => r = .Ok c)
      (iterate (fun x : Iter Record × Vec Resource =>
        descriptor.register.Schema.add_file_resources_at_loop.body empty x.1 x.2)
        (xs.length + 1) (⟨xs⟩, rs)) (Goes (Offer empty) Ok rs xs) := by
  refine each (body := fun x => descriptor.register.Schema.add_file_resources_at_loop.body empty x.1 x.2)
    (fun xs rs => (∀ x ∈ xs, Fit x) ∧ rs.val.length + xs.length < UScalarTy.Usize.size)
    (fun _ _ => known rfl (ret (.done rfl))) (fun x xs rs inv => ⟨?_, ?_⟩) xs rs ⟨fit, room⟩
  · exact known rfl (offer_turn empty rs (inv.1 x (by simp)) (by simp only [List.length_cons] at inv; omega))
  · intro s' st
    have len : s'.val.length ≤ rs.val.length + 1 := by
      obtain ⟨w, e, h⟩ := offer_ok st
      cases e
      rcases h with rfl | ⟨r, hw⟩
      · omega
      · rw [hw]; simp
    constructor
    · intro y hy; exact inv.1 y (by simp [hy])
    · simp only [List.length_cons] at inv; omega

theorem then_of_unique {P : Ans α → Prop} {Q : α → Ans β → Prop} {a} (h : ∀ r, P r ↔ r = .Ok a) :
    Then P Q = Q a := by
  funext o; apply propext; constructor
  · rintro (⟨a', p, q⟩ | ⟨e, p, h'⟩)
    · cases (h _).mp p; exact q
    · cases (h _).mp p
  · intro q; exact .inl ⟨a, (h _).mpr rfl, q⟩

theorem definitions_fit {s : Schema} {f : descriptor.schema.File} {defs}
    (sound : Sound f) (h : FileDefinitions s f (.Ok defs)) : ∀ d ∈ defs.val, Fit d := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · exact kids_fit sound.2.2 h
  · cases h
    intro d hd
    simp [alloc.vec.Vec.new] at hd

theorem definitions_count {s : Schema} {f : descriptor.schema.File} {defs}
    (sound : Sound f) (h : FileDefinitions s f (.Ok defs)) : defs.val.length ≤ 16777216 := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · exact Nat.le_trans (kids_count h) (Nat.le_trans (SchemaTotalBound.allCostAt_le_allCost _ _) sound.2.2)
  · cases h; simp [alloc.vec.Vec.new]

theorem file_resources_at_gives {s : Schema} (linked : Linked s) {i : Std.Usize}
    {f : descriptor.schema.File} (here : s.files.val[i.val]? = some f) (available : Vec Resource)
    (room : available.val.length + 16777216 < UScalarTy.Usize.size) :
    Gives Settled (descriptor.register.Schema.add_file_resources_at s i available)
      (FileResource s available f) := by
  unfold descriptor.register.Schema.add_file_resources_at FileResource
  obtain ⟨defs, run⟩ := Gives.total (definitions_give linked here)
  have spec : ∀ r, descriptor.register.Schema.file_resource_definitions s i = .ok r ↔
      FileDefinitions s f r := (definitions_give linked here).iff
  have hf := List.mem_of_getElem? here
  rw [run]
  cases defs with
  | Ok records =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have unique : ∀ r, FileDefinitions s f r ↔ r = .Ok records := by
      intro r
      rw [← spec r, run]
      exact ⟨fun h => (Result.ok.inj h).symm, fun h => by rw [h]⟩
    have declared : FileDefinitions s f (.Ok records) := (unique _).mpr rfl
    rw [then_of_unique unique]
    refine known (textFrom _) (known rfl ?_)
    obtain ⟨c, b, e, v, q⟩ := offers_give (alloc.vec.Vec.new _) available records.val
      (definitions_fit (linked.sound f hf) declared)
      (by
        have := definitions_count (linked.sound f hf) declared
        omega)
    refine known e ?_
    cases v
    exact ⟨(.Ok (), c), .Ok c, rfl, .ok, q⟩
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have one : ∀ r, FileDefinitions s f r ↔ r = .Err e := by
      intro r
      rw [← spec r, run]
      exact ⟨fun h => (Result.ok.inj h).symm, fun h => by rw [h]⟩
    rw [show Then (FileDefinitions s f) (fun d => Goes (Offer (alloc.vec.Vec.new _)) Ok available d.val) =
        fun o => o = .Err e from ?_]
    · exact ret (Settled.err (s := available))
    · funext o; apply propext; constructor
      · rintro (⟨a, p, q⟩ | ⟨e', p, h⟩)
        · exact absurd ((one _).mp p) (by simp)
        · have := (one _).mp p
          cases this
          exact h
      · intro h; exact .inr ⟨e, (one _).mpr rfl, h⟩

theorem offer_growth {t rs v w} (h : Offer t rs v (.Ok w)) : w.val.length ≤ rs.val.length + 1 := by
  obtain ⟨s, e, h⟩ := offer_ok h
  cases e
  rcases h with rfl | ⟨r, hw⟩
  · omega
  · rw [hw]; simp

theorem offers_length {t rs xs} :
    ∀ w, Goes (Offer t) Ok rs xs (.Ok w) → w.val.length ≤ rs.val.length + xs.length := by
  induction xs generalizing rs with
  | nil =>
    intro w h
    cases h with
    | nil h => cases h; simp
  | cons x xs ih =>
    intro w h
    cases h with
    | on h hrest =>
      have one := offer_growth h
      have rest := ih _ hrest
      simp only [List.length_cons]
      omega

theorem file_resource_length {s : Schema} {f : descriptor.schema.File} {rs o} (sound : Sound f)
    (h : FileResource s rs f o) : ∀ w, o = .Ok w → w.val.length ≤ rs.val.length + 16777216 := by
  intro w e
  have h' : Then (FileDefinitions s f) (fun d => Goes (Offer (alloc.vec.Vec.new _)) Ok rs d.val) (.Ok w) := e ▸ h
  rcases h' with ⟨defs, declared, run⟩ | ⟨err, p, bad⟩
  · have count := definitions_count sound declared
    have len := offers_length w run
    omega
  · cases bad

theorem room_shrink {a b d k S : Nat} (h : a + d * k < S) (hb : b ≤ a + k) (hd : 1 ≤ d) :
    b + (d - 1) * k < S := by
  have e : (d - 1) * k + k = d * k := by
    have h' : (d - 1) + 1 = d := Nat.sub_add_cancel hd
    calc (d - 1) * k + k = (d - 1) * k + 1 * k := by rw [Nat.one_mul]
      _ = ((d - 1) + 1) * k := (Nat.add_mul _ _ _).symm
      _ = d * k := by rw [h']
  omega

theorem files_scan {s : Schema} (linked : Linked s) (fuel : Nat) (i : Std.Usize) (available : Vec Resource)
    (le : i.val ≤ s.files.val.length)
    (room : available.val.length + (s.files.val.length - i.val) * 16777216 < UScalarTy.Usize.size)
    (budget : s.files.val.length - i.val < fuel) :
    Gives Settled (iterate (fun x : Vec Resource × Std.Usize =>
      descriptor.register.Schema.add_file_resources_loop.body s x.1 x.2) fuel (available, i))
      (Goes (FileResource s) Ok available (s.files.val.drop i.val)) := by
  induction fuel generalizing i available with
  | zero => omega
  | succ n ih =>
    rw [iterate]
    by_cases lt : i.val < s.files.val.length
    · have test : i < alloc.vec.Vec.len s.files := lt
      have here : s.files.val[i.val]? = some s.files.val[i.val] := List.getElem?_eq_getElem lt
      have room' : available.val.length + 16777216 < UScalarTy.Usize.size := by
        have h1 : 1 ≤ s.files.val.length - i.val := by omega
        have h2 : 16777216 ≤ (s.files.val.length - i.val) * 16777216 := Nat.le_mul_of_pos_left _ h1
        omega
      obtain ⟨c, b, ev, v, q⟩ := file_resources_at_gives linked here available room'
      let j : Std.Usize := ⟨i.val + 1, by have := linked.few; omega⟩
      have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := advance_known i j rfl
      have drop : s.files.val.drop i.val = s.files.val[i.val] :: s.files.val.drop j.val := by
        rw [List.drop_eq_getElem_cons lt]
        rfl
      unfold descriptor.register.Schema.add_file_resources_loop.body
      simp only [ite_eq_left test]
      rw [ev]
      simp only [bind_ok]
      cases c with
      | mk r available1 =>
        cases r with
        | Ok u =>
          cases u
          cases v with
          | ok =>
            have len := file_resource_length (linked.sound _ (List.getElem_mem lt)) ((q _).mpr rfl)
            obtain ⟨b2, out, run2, v2, uq2⟩ := ih j available1 (by dsimp [j]; omega) (by
              have h1 : s.files.val.length - j.val = s.files.val.length - i.val - 1 := by dsimp [j]; omega
              have hd : 1 ≤ s.files.val.length - i.val := by omega
              have step := room_shrink (S := UScalarTy.Usize.size) room (k := 16777216) (len available1 rfl) hd
              omega) (by dsimp [j]; omega)
            refine ⟨b2, out, ?_, v2, fun o => ⟨fun h => ?_, fun h => ?_⟩⟩
            · simp only [add]; exact run2
            · rw [drop] at h
              cases h with
              | err hstep => cases ((q _).mp hstep)
              | on hstep hrest =>
                have same : _ = available1 := core.result.Result.Ok.inj ((q _).mp hstep)
                cases same
                exact (uq2 o).mp hrest
            · rw [drop]
              exact Goes.on ((q _).mpr rfl) ((uq2 o).mpr h)
        | Err e =>
          cases v with
          | err =>
            refine ⟨(.Err e, available1), .Err e, ?_, Settled.err, fun o => ⟨fun h => ?_, fun h => ?_⟩⟩
            · simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Pure.pure]
            · rw [drop] at h
              cases h with
              | err hstep => cases ((q _).mp hstep); rfl
              | on hstep hrest => cases ((q _).mp hstep)
            · rw [drop, h]
              exact Goes.err ((q _).mpr rfl)
    · have test : ¬ i < alloc.vec.Vec.len s.files := lt
      have eq : i.val = s.files.val.length := by omega
      have drop : s.files.val.drop i.val = [] := by rw [List.drop_eq_nil_iff]; omega
      unfold descriptor.register.Schema.add_file_resources_loop.body
      simp only [ite_eq_right test]
      rw [drop]
      refine (ret (Settled.ok (s := available))).same fun o => ⟨?_, fun h => ?_⟩
      · intro h; cases h with | nil h => exact h
      · exact Goes.nil (step := FileResource s) (stop := Ok) (s := available) (r := o) h

def CloneAll (own : Vec Resource) : Ans (Vec Resource) → Prop :=
  fun o => ∃ w, o = .Ok w ∧ w.val = own.val

def CloneStep (s : Vec Resource) (x : Resource) : Ans (Vec Resource) → Prop :=
  fun o => ∃ w, w.val = s.val ++ [x] ∧ o = .Ok w

theorem goes_clone {s xs o} (h : Goes CloneStep Ok s xs o) :
    ∃ w, o = .Ok w ∧ w.val = s.val ++ xs := by
  have ok : ∀ (s : Vec Resource) (x : Resource) (o : Ans (Vec Resource)), CloneStep s x o → ∃ s', o = .Ok s' :=
    fun s x o h => ⟨h.choose, h.choose_spec.2⟩
  obtain ⟨t, e⟩ := goes_ok ok h
  have keep := Goes.keeps (Inv := fun ys st => st.val ++ ys = s.val ++ xs)
    (fun x ys st st' inv h => by
      obtain ⟨w, hw, e⟩ := h
      have sw : st' = w := core.result.Result.Ok.inj e
      rw [sw, hw, List.append_assoc]
      simpa using inv)
    (xs := xs) (s := s) (by rfl) (e ▸ h)
  exact ⟨t, e, by simpa using keep⟩

theorem clones_give (own : Vec Resource) (cap : own.val.length + 1 < UScalarTy.Usize.size) :
    Gives (fun c r => r = .Ok c)
      (descriptor.register.Schema.available_resources_loop ⟨own.val⟩ (alloc.vec.Vec.new Resource))
      (CloneAll own) := by
  have run : Gives (fun c r => r = .Ok c)
      (loop (fun x => descriptor.register.Schema.available_resources_loop.body x.1 x.2)
        (⟨own.val⟩, alloc.vec.Vec.new Resource))
      (Goes CloneStep Ok (alloc.vec.Vec.new Resource) own.val) := by
    refine each (body := fun x => descriptor.register.Schema.available_resources_loop.body x.1 x.2)
      (fun xs s => s.val ++ xs = own.val)
      (fun s h => ?_) (fun x xs s inv => ⟨?_, ?_⟩) own.val (alloc.vec.Vec.new Resource) (by simp)
    · exact ret (Ended.done rfl)
    · have le : s.val.length ≤ own.val.length := by rw [← inv]; simp
      have room : s.val.length + 1 < UScalarTy.Usize.size := by omega
      exact known rfl (known (CatalogReady.resource_same x)
        (push_gives room fun w _ => ret (Turned.on (V := fun c r => r = .Ok c) (xs := xs) (s := w))))
    · intro s' st
      obtain ⟨w, hw, e⟩ := st
      have sw : s' = w := core.result.Result.Ok.inj e
      rw [sw, hw, List.append_assoc]
      simpa using inv
  obtain ⟨c, b, e, v, q⟩ := run
  have cval : c.val = own.val := by
    obtain ⟨w, e', hw⟩ := goes_clone ((q _).mpr rfl)
    have wc : w = c := core.result.Result.Ok.inj (e'.symm.trans v)
    rw [← wc]
    simpa using hw
  refine ⟨c, b, e, v, fun b' => ⟨?_, ?_⟩⟩
  · rintro ⟨w, e', hw⟩
    cases e'
    rw [show w = c from Slice.val_inj (by rw [hw, cval])]
    exact v.symm
  · intro h
    subst h
    cases v
    exact ⟨c, rfl, cval⟩

theorem then_ok_state {P : Ans α → Prop} : Then P (fun a => Ok a) = P := by
  funext o; apply propext
  cases o with
  | Ok a => simp [Then, Ok]
  | Err e => simp [Then, Ok]

theorem messages_length {s rs ms} :
    ∀ w, Goes (MessageResource s) Ok rs ms (.Ok w) → w.val.length ≤ rs.val.length + ms.length := by
  induction ms generalizing rs with
  | nil =>
    intro w h
    cases h with
    | nil h => cases h; simp
  | cons m ms ih =>
    intro w h
    cases h with
    | on h hrest =>
      have one := message_length h
      have rest := ih _ hrest
      simp only [List.length_cons]
      omega

theorem files_give {s : Schema} (linked : Linked s) (available : Vec Resource)
    (room : available.val.length + s.files.val.length * 16777216 < UScalarTy.Usize.size) :
    Gives Settled (descriptor.register.Schema.add_file_resources s available)
      (Goes (FileResource s) Ok available s.files.val) := by
  unfold descriptor.register.Schema.add_file_resources
  have budget : s.files.val.length - (⟨0, by decide⟩ : Std.Usize).val <
      UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val := by
    have big : 16777216 < UScalarTy.Usize.size := by decide
    have := linked.few
    show s.files.val.length - 0 < UScalarTy.Usize.size - 0
    omega
  have run := files_scan linked (UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val)
    (⟨0, by decide⟩ : Std.Usize) available (by simp) ?_ budget
  · show Gives Settled (iterate (fun x : Vec Resource × Std.Usize =>
      descriptor.register.Schema.add_file_resources_loop.body s x.1 x.2)
      (UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val) (available, ⟨0, by decide⟩))
      (Goes (FileResource s) Ok available s.files.val)
    simpa using run
  · simpa using room

theorem available_gives {s : Schema} (linked : Linked s) (own : Vec Resource)
    (small : own.val.length ≤ 2048) :
    Gives Eq (descriptor.register.Schema.available_resources s (alloc.vec.Vec.deref own))
      (AvailableResources s own) := by
  unfold descriptor.register.Schema.available_resources AvailableResources
  have cap : own.val.length + 1 < UScalarTy.Usize.size :=
    Nat.lt_of_le_of_lt (Nat.succ_le_succ small) (by decide)
  obtain ⟨c, b, run, v, q⟩ := clones_give own cap
  have cval : c.val = own.val := by
    obtain ⟨w, e', hw⟩ := (q _).mpr rfl
    have wc : w = c := core.result.Result.Ok.inj (e'.symm.trans v)
    rw [← wc]
    exact hw
  have ceq : c = own := Slice.val_inj cval
  rw [ceq] at run
  simp only [core.slice.iter.iter_eq_ok, alloc.vec.Vec.deref_eq, bind_ok]
  rw [run]
  simp only [bind_ok]
  have mroom : own.val.length + s.messages.val.length < UScalarTy.Usize.size := by
    have big : 2048 + 1099511627776 < UScalarTy.Usize.size := by decide
    have := linked.wide.messages
    omega
  refine tries_state (V := Eq) (messages_give linked own mroom) (fun rs hmsg => ?_) (fun e st => ?_)
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have froom : rs.val.length + s.files.val.length * 16777216 < UScalarTy.Usize.size := by
      have big : (2048 + 1099511627776) + 16777216 * 16777216 < UScalarTy.Usize.size := by decide
      have mlen := messages_length rs hmsg
      have few := linked.few
      have wide := linked.wide.messages
      omega
    rw [← then_ok_state (P := Goes (FileResource s) Ok rs s.files.val)]
    refine tries_state (V := Eq) (files_give linked rs froom) (fun rs' hfile => ?_) (fun e st => ?_)
    · exact known rfl (ret rfl)
    · exact ⟨.Err e, by simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok, Pure.pure], rfl⟩
  · exact ⟨.Err e, by simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, bind_ok, Pure.pure], rfl⟩


end
#print axioms messages_give
#print axioms definitions_give
#print axioms file_resources_at_gives
#print axioms files_give
#print axioms offers_give
#print axioms clones_give
#print axioms available_gives
