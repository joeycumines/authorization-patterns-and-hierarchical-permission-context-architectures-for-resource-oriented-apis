module
public import AuthzProof.MessageReads

/-! Reading nested messages level by level ends, and gives exactly the messages declared. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.SchemaDecodeExact (Qualified InheritMeaning)
open AuthzProof.SchemaDecodeFieldsExact (integerVal numberVal CheckSymbolMeaning)
open AuthzProof.SchemaTotalBound (allCost allCostAt levelBudget declBudget)
open AuthzProof.ClientGatewayLaws.RecordMessages (ParseReading)

namespace AuthzProof.Gives
variable {α β γ σ ε : Type}

/-- A rule that a call obeys is the whole rule if it has one answer. -/
theorem all {V : γ → β → Prop} {x : Result γ} {Q Q' : β → Prop} (h : Gives V x Q) (i : ∀ b, Q b → Q' b) (u : ∀ a b, Q' a → Q' b → a = b) :
    Gives V x Q' := by
  obtain ⟨c, b, e, v, q⟩ := h
  exact ⟨c, b, e, v, fun b' => ⟨fun h => u _ _ h (i _ ((q b).mpr rfl)), fun h => h ▸ i _ ((q b).mpr rfl)⟩⟩

/-- A function that returns a value and the state it changed: an error leaves no state to speak of. -/
inductive Paired : core.result.Result β ε × σ → core.result.Result (σ × β) ε → Prop
  | ok {b s} : Paired (.Ok b, s) (.Ok (s, b))
  | err {e s} : Paired (.Err e, s) (.Err e)

theorem pick_and {V : γ → β → Prop} {c p q : Prop} [Decidable c] {x : Result Bool} {b} {E K : Result γ} {P Q : β → Prop} (i : c ↔ p)
    (e : x = .ok b) (h : b = true ↔ q) (hp : Gives V E P) (hq : ¬ (p ∧ q) → Gives V K Q) :
    Gives V (if c then x >>= fun b => if b = true then E else K else K) (Pick (p ∧ q) P Q) := by
  cases propext i; cases propext h; subst e
  by_cases a : c <;> cases b <;> simp only [a, ite_true, ite_false, bind_ok, true_and, false_and, Bool.false_eq_true, pick_true True.intro, pick_false id] <;>
    first | exact hp | exact hq (by simp [a])
end AuthzProof.Gives

namespace AuthzProof.SchemaRules
open Gives DescriptorSize
variable {γ : Type}

/-! ## The messages waiting for the next level -/

/-- What one field adds to the queue. -/
def Waits (mk : Record → Declaration) (n : Std.U32) (v : Vec Declaration) (f : wire.Field) : Ans (Vec Declaration) → Prop :=
  Pick (Record.Payload f n) (Then (ParseReading f) fun d => Adds v (mk d) Ok) (Ok v)

theorem waits {mk n fs} : ∀ {v : Vec Declaration} {o}, Goes (Waits mk n) Ok v fs o →
    (∃ ds, Record.Readings ParseReading (Record.occurrences fs n) (.Ok ds) ∧ ∃ w : Vec Declaration, w.val = v.val ++ ds.map mk ∧ o = .Ok w) ∨
    ∃ e, Record.Readings ParseReading (Record.occurrences fs n) (.Err e) ∧ o = .Err e := by
  induction fs with
  | nil => intro v o h; cases h with | nil h => exact .inl ⟨[], .nil, v, by simp, h⟩
  | cons f fs ih =>
    intro v o h
    by_cases p : Record.Payload f n
    · have occ : Record.occurrences (f :: fs) n = f :: Record.occurrences fs n := by simp [Record.occurrences, p]
      rw [occ]
      cases h with
      | err h =>
        rw [Waits, pick_true p] at h
        rcases h with ⟨_, _, _, _, h⟩ | ⟨e, h, k⟩
        · cases h
        · cases k; exact .inr ⟨_, .first h, rfl⟩
      | on h rest =>
        rw [Waits, pick_true p] at h
        obtain ⟨d, hd, w, hw, k⟩ := Then.ok h
        cases k
        rcases ih rest with ⟨ds, hds, w', hw', k⟩ | ⟨e, he, k⟩
        · exact .inl ⟨d :: ds, .keep hd hds, w', by rw [hw', hw]; simp, k⟩
        · exact .inr ⟨e, .later hd he, k⟩
    · have occ : Record.occurrences (f :: fs) n = Record.occurrences fs n := by simp [Record.occurrences, p]
      rw [occ]
      cases h with
      | err h => rw [Waits, pick_false p] at h; cases h
      | on h rest => rw [Waits, pick_false p] at h; cases h; exact ih rest

theorem nested_unique {v p f r n a b} (ha : Nested v p f r n a) (hb : Nested v p f r n b) : a = b := by
  have u := fun {a b} => (kids_gives r n).unique (a := a) (b := b)
  rcases ha with ⟨d, hd, w, hw, rfl⟩ | ⟨e, he, rfl⟩ <;> rcases hb with ⟨d', hd', w', hw', rfl⟩ | ⟨e', he', rfl⟩
  · cases u hd hd'; rw [Slice.val_inj (hw.trans hw'.symm)]
  · cases u hd he'
  · cases u he hd'
  · cases u he he'; rfl

theorem nested_gives {v : Vec Declaration} (p f) {r : Record} (n) (room : v.val.length + r.fields.val.length < UScalarTy.Usize.size) :
    Gives Settled (descriptor.schema.fields.enqueue v p f r n) (Nested v p f r n) := by
  refine (each (step := Waits (fun record => { parent := p, features := f, record := record }) n) (stop := Ok) (V := Settled)
    (body := fun x => descriptor.schema.fields.enqueue_loop.body p f n x.1 x.2)
    (fun xs v => v.val.length + xs.length < UScalarTy.Usize.size) (fun v _ => known rfl (ret (.done .ok)))
    (fun d xs v inv => ⟨?_, ?_⟩) _ _ room).all (fun o h => ?_) fun _ _ => nested_unique
  · refine known rfl (known (Record.payload d n) (pick_known (fun has => ?_) fun _ => ret .on))
    obtain ⟨_, data, hd⟩ := has
    have eb : descriptor.record.bytes d = .ok (.Ok data) := (Record.bytes_exact d (.Ok data)).mpr hd
    refine known (textClone p) (known eb ?_)
    have rule : ParseReading d = fun a => descriptor.record.Record.parse data = .ok a := by funext a; simp [ParseReading, hd]
    rw [rule]
    obtain ⟨a, ea, -⟩ := ClientGatewayLaws.RecordParse.total data
    refine tries (of_iff ⟨a, ea⟩ fun _ => Iff.rfl) (fun x _ => push_gives ?_ fun w _ => ret .on) (by passes)
    simp only [List.length_cons] at inv; dsimp only; omega
  · intro s' h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨_, _, w, hw, e⟩ := Then.ok h
      cases e; rw [hw]; simp at inv ⊢; omega
    · cases h; simp at inv ⊢; omega
  · rcases waits h with ⟨ds, hds, w, hw, rfl⟩ | ⟨e, he, rfl⟩
    · have few : ds.length < UScalarTy.Usize.size := by
        rw [hds.length_eq]; exact Nat.lt_of_le_of_lt (List.length_filter_le ..) r.fields.bound
      exact .inl ⟨⟨ds, few⟩, ⟨ds, hds, rfl⟩, w, hw, rfl⟩
    · exact .inr ⟨e, Record.Readings.firstFault_iff.mp he, rfl⟩

theorem readings_cost {n fs} : ∀ {ds}, Record.Readings ParseReading (Record.occurrences fs n) (.Ok ds) →
    (ds.map fun d => 1 + allCost d.fields.val).sum ≤ allCostAt n fs := by
  induction fs with
  | nil => intro ds h; cases h; simp
  | cons f fs ih =>
    intro ds h
    rw [SchemaTotalBound.allCostAt_cons]
    by_cases p : Record.Payload f n
    · rw [show Record.occurrences (f :: fs) n = f :: Record.occurrences fs n by simp [Record.occurrences, p]] at h
      cases h with
      | keep hd tl =>
        obtain ⟨num, data, v⟩ := p
        have := ih tl
        have := (SchemaTotalBound.record_parse_bound (by simpa [ParseReading, v] using hd)).2
        simp [SchemaTotalBound.fieldCostAt, SchemaTotalBound.fieldCost, num, v]; omega
    · rw [show Record.occurrences (f :: fs) n = Record.occurrences fs n by simp [Record.occurrences, p]] at h
      have := ih h; omega

/-- A message or file fit to be read at depth `n`. -/
def Good (n : Nat) (d : Declaration) : Prop := Fit d.record ∧ d.parent.val.length ≤ n * 16777217

theorem length_budget (ds : List Declaration) : ds.length ≤ levelBudget ds := by
  induction ds with
  | nil => simp
  | cons d ds ih => rw [SchemaTotalBound.levelBudget_cons, declBudget, List.length_cons]; omega

theorem nested_budget {v : Vec Declaration} {p f r n w} (h : Nested v p f r n (.Ok w)) :
    levelBudget w.val ≤ levelBudget v.val + allCostAt n r.fields.val := by
  obtain ⟨ds, ⟨l, hl, hds⟩, w', hw, e⟩ := Then.ok h
  cases e
  have := readings_cost hl
  rw [hw, SchemaTotalBound.levelBudget_append, hds]
  simp only [levelBudget, List.map_map] at this ⊢
  exact Nat.add_le_add_left this _

theorem nested_good {v : Vec Declaration} {p : Text} {f r n w j} (h : Nested v p f r n (.Ok w)) (fit : Fit r)
    (hp : p.val.length ≤ j * 16777217) (hv : ∀ d ∈ v.val, Good j d) : ∀ d ∈ w.val, Good j d := by
  obtain ⟨ds, hds, w', hw, e⟩ := Then.ok h
  cases e
  intro d m
  rw [hw, List.mem_append, List.mem_map] at m
  rcases m with m | ⟨r', m, rfl⟩
  · exact hv d m
  · exact ⟨kids_fit fit hds r' m, hp⟩

theorem nested_none {v : Vec Declaration} {p f r n w} (h : Nested v p f r n (.Ok w)) (none : ¬ Has r n) : w.val = v.val := by
  obtain ⟨ds, ⟨l, hl, hds⟩, w', hw, e⟩ := Then.ok h
  cases e
  have : Record.occurrences r.fields.val n = [] := by
    rw [Record.occurrences, List.filter_eq_nil_iff]; intro f m; simp; exact fun p => none ⟨f, m, p⟩
  rw [this] at hl; cases hl
  rw [hw, hds]; simp

/-! ## One message -/

theorem apart {a b c d : Std.U32} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (fs : List wire.Field) :
    allCostAt a fs + allCostAt b fs + allCostAt c fs + allCostAt d fs ≤ allCost fs := by
  induction fs with
  | nil => simp [allCostAt, allCost]
  | cons f fs ih =>
    simp only [SchemaTotalBound.allCostAt_cons, SchemaTotalBound.allCost_cons, SchemaTotalBound.fieldCostAt]
    by_cases ha : f.number = a
    · simp [ha, ab, ac, ad]; omega
    · by_cases hb : f.number = b
      · simp [hb, ab.symm, bc, bd]; omega
      · by_cases hc : f.number = c
        · simp [hc, ac.symm, bc.symm, cd]; omega
        · by_cases hd : f.number = d
          · simp [hd, ad.symm, bd.symm, cd.symm]; omega
          · simp [ha, hb, hc, hd]; omega

theorem named_length {p n full : Text} (h : Qualified p n full) : full.val.length ≤ p.val.length + 1 + n.val.length := by
  rcases h with ⟨_, rfl⟩ | ⟨_, h⟩
  · omega
  · rw [h]; simp; omega

/-- What reading one level keeps true, with room left for `k` more declarations. -/
def Steady (depth k : Nat) (xs : List Declaration) (s : Schema × Vec Declaration) : Prop :=
  Wide s.1 (levelBudget xs + levelBudget s.2.val + k) ∧ (∀ d ∈ xs, Good depth d) ∧ (∀ d ∈ s.2.val, Good (depth + 1) d) ∧
  (depth = 64 → s.2.val = [])

theorem message_keeps {file base p3 depth k} {d : Declaration} {xs s s'} (inv : Steady depth k (d :: xs) s)
    (h : MessageDecl file base p3 depth s d (.Ok s')) : Steady depth k xs s' := by
  obtain ⟨w, gx, gw, deep⟩ := inv
  obtain ⟨fit, par⟩ := gx d (by simp)
  rcases h with ⟨_, h⟩ | ⟨shallow, h⟩
  · cases h
  obtain ⟨n, hn, full, hf, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨wait, hw, h⟩ := Then.ok h
  obtain ⟨s1, h1, h⟩ := Then.ok h
  obtain ⟨s2, h2, v, hv, e⟩ := Then.ok h
  cases e
  have b := nested_budget hw
  have a := apart (a := tag 3) (b := tag 4) (c := tag 6) (d := tag 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    d.record.fields.val
  rw [SchemaTotalBound.levelBudget_cons, declBudget] at w
  have w1 := enums_wide (k := 1 + allCostAt (tag 6) d.record.fields.val + allCostAt (tag 3) d.record.fields.val + levelBudget xs + levelBudget s.2.val + k) h1
    (w.less (by omega))
  have w2 := extensions_wide (k := 1 + allCostAt (tag 3) d.record.fields.val + levelBudget xs + levelBudget s.2.val + k) h2 (w1.less (by omega))
  refine ⟨?_, fun d m => gx d (by simp [m]), nested_good hw fit ?_ gw, fun is64 => ?_⟩
  · obtain ⟨_, _, _, _, _⟩ := w2
    constructor <;> simp [hv] <;> omega
  · have := named_length hf; have : n.val.length ≤ 16777216 := local_short fit hn; omega
  · rw [nested_none hw fun has => shallow ⟨is64, has⟩]; exact deep is64

set_option hygiene false in
/-- Everything after the depth check, which the translation repeats. -/
macro "message_rest" : tactic => `(tactic| (
  refine tries (local_gives d.record) (fun n hn => named_gives (named_room hp (local_short fit hn)) fun full hf => ?_) (by passes)
  refine tries (symbol_gives s full) (fun _ _ => ?_) (by passes)
  refine tries (merged_gives _ fit) (fun options ho => ?_) (by passes)
  refine tries (inherit_gives d.features _ (merged_fit fit ho)) (fun features _ => ?_) (by passes)
  refine tries (fields_gives features p3 fit) (fun fields _ => ?_) (by passes)
  refine tries_state (nested_gives full features _ qroom) (fun waiting _ => ?_) (by passes)
  have hfull : full.val.length ≤ 4294967296 := by
    have := named_length hf; have : n.val.length ≤ 16777216 := local_short fit hn; omega
  refine tries_state (enums_gives base (tag 4) hfull fit (w.less (by omega))) (fun s1 h1 => ?_) (by passes)
  have w1 := enums_wide (k := 1 + allCostAt (tag 6) d.record.fields.val) h1 (w.less (by omega))
  refine tries_state (extensions_gives file features p3 (tag 6) fit (w1.less (by omega))) (fun s2 h2 => ?_) (by passes)
  have w2 := extensions_wide (k := 1) h2 (w1.less (by omega))
  refine known rfl (known (number_known options _) (push_gives ?_ fun v _ => ret .on))
  have := w2.messages; exact Nat.lt_of_le_of_lt this (by decide)))

theorem message_gives {file base p3} {depth : Std.Usize} {d : Declaration} {xs} {s : Schema} {next : Vec Declaration}
    (le : depth.val ≤ 64) (inv : Steady depth.val 0 (d :: xs) (s, next)) :
    Gives (Turned Paired xs) (descriptor.schema.fields.Schema.read_level_loop.body file base p3 depth ⟨d :: xs⟩ s next)
      (MessageDecl file base p3 depth.val (s, next) d) := by
  obtain ⟨w, gx, gw, deep⟩ := inv
  obtain ⟨fit, par⟩ := gx d (by simp)
  have hp : d.parent.val.length ≤ 4294967296 := by omega
  have a := apart (a := tag 3) (b := tag 4) (c := tag 6) (d := tag 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    d.record.fields.val
  rw [SchemaTotalBound.levelBudget_cons, declBudget] at w
  have qroom : next.val.length + d.record.fields.val.length < UScalarTy.Usize.size := by
    have := count_le d.record.fields.val
    have : next.val.length ≤ levelBudget next.val := length_budget _
    have := w.files
    exact Nat.lt_of_le_of_lt (show _ ≤ 1099511627776 by dsimp only at this; omega) (by decide)
  obtain ⟨b3, e3, h3⟩ := has_known d.record (tag 3)
  refine known rfl (pick_and ⟨fun h => by rw [h], fun h => UScalar.val_inj h⟩ e3 h3 (ret (.err .err)) fun _ => ?_)
  message_rest

/-! ## Levels -/

theorem level_gives {file base p3} {depth : Std.Usize} {ds : Slice Declaration} {s : Schema} (le : depth.val ≤ 64)
    (w : Wide s (levelBudget ds.val)) (good : ∀ d ∈ ds.val, Good depth.val d) :
    Gives Paired (descriptor.schema.fields.Schema.read_level s file ds base p3 depth) (Level file base p3 depth.val s ds.val) := by
  refine each (body := fun x => descriptor.schema.fields.Schema.read_level_loop.body file base p3 depth x.1 x.2.1 x.2.2)
    (Steady depth.val 0) (fun s _ => known rfl (ret (.done .ok)))
    (fun d xs s inv => ⟨message_gives le inv, fun s' h => message_keeps inv h⟩) ds.val (s, alloc.vec.Vec.new _)
    ⟨w.less (by simp [levelBudget]), good, by simp, fun _ => rfl⟩

theorem level_keeps {file base p3 depth k ds} {s s' : Schema} {waiting} (w : Wide s (levelBudget ds + k)) (good : ∀ d ∈ ds, Good depth d)
    (h : Level file base p3 depth s ds (.Ok (s', waiting))) :
    Wide s' (levelBudget waiting.val + k) ∧ (∀ d ∈ waiting.val, Good (depth + 1) d) ∧ (depth = 64 → waiting.val = []) := by
  obtain ⟨w, _, g, e⟩ := Goes.keeps (Steady depth k) (fun _ _ _ _ inv h => message_keeps inv h)
    ⟨w.less (by simp [levelBudget]), good, by simp, fun _ => rfl⟩ h
  exact ⟨w.less (by simp [levelBudget]), g, e⟩

theorem levels_gives {file base p3} : ∀ (j n : Nat) (depth : Std.Usize) (s : Schema) (ds : Vec Declaration), depth.val + j = 64 → j + 2 ≤ n →
    Wide s (levelBudget ds.val) → (∀ d ∈ ds.val, Good (depth.val + 1) d) → (depth.val = 64 → ds.val = []) →
    Gives Settled (iterate (fun x => descriptor.schema.fields.Schema.read_types_loop.body file base p3 x.1 x.2.1 x.2.2) n (s, ds, depth))
      (Levels file base p3 depth.val s ds.val) := by
  intro j
  induction j with
  | zero =>
    intro n depth s ds at64 le _ _ empty
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e := empty (by omega)
    rw [e]
    have run : descriptor.schema.fields.Schema.read_types_loop.body file base p3 s ds depth = .ok (.done (.Ok (), s)) := by
      simp [descriptor.schema.fields.Schema.read_types_loop.body, empty_known, e]
    exact ⟨_, _, by simp [iterate, run], .ok, fun b => ⟨fun h => by cases h; rfl, fun h => h ▸ .nil⟩⟩
  | succ j ih =>
    intro n depth s ds below le w good _
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    by_cases e : ds.val = []
    · rw [e]
      have run : descriptor.schema.fields.Schema.read_types_loop.body file base p3 s ds depth = .ok (.done (.Ok (), s)) := by
        simp [descriptor.schema.fields.Schema.read_types_loop.body, empty_known, e]
      exact ⟨_, _, by simp [iterate, run], .ok, fun b => ⟨fun h => by cases h; rfl, fun h => h ▸ .nil⟩⟩
    · obtain ⟨deeper, add, val⟩ : ∃ d : Std.Usize, HAdd.hAdd depth (⟨1, by decide⟩ : Std.Usize) = Result.ok d ∧ d.val = depth.val + 1 :=
        ⟨_, UScalar.add_of_lt depth (⟨1, by decide⟩ : Std.Usize) (Nat.lt_of_le_of_lt (show depth.val + 1 ≤ 64 by omega) (by decide)), rfl⟩
      obtain ⟨c, r, run, v, q⟩ := level_gives (file := file) (base := base) (p3 := p3) (depth := deeper) (ds := ds) (s := s) (by omega) w (by rw [val]; exact good)
      rw [val] at q
      change descriptor.schema.fields.Schema.read_level s file (alloc.vec.Vec.deref ds) base p3 deeper = _ at run
      obtain ⟨d, rest, cons⟩ := List.exists_cons_of_ne_nil e
      rw [cons] at q ⊢
      cases v with
      | @err x s' =>
        have step : descriptor.schema.fields.Schema.read_types_loop.body file base p3 s ds depth = .ok (.done (.Err x, s')) := by
          simp only [descriptor.schema.fields.Schema.read_types_loop.body, empty_known, e, decide_false, Bool.false_eq_true, ite_false, bind_ok, add, run]; rfl
        refine ⟨(.Err x, s'), _, by simp [iterate, step], .err, fun b => ⟨fun h => ?_, fun h => h ▸ .err ((q _).mpr rfl)⟩⟩
        cases h with
        | err h => cases (q _).mp h; rfl
        | next h _ => cases (q _).mp h
      | @ok waiting s' =>
        have step : descriptor.schema.fields.Schema.read_types_loop.body file base p3 s ds depth = .ok (.cont (s', waiting, deeper)) := by
          simp only [descriptor.schema.fields.Schema.read_types_loop.body, empty_known, e, decide_false, Bool.false_eq_true, ite_false, bind_ok, add, run]; rfl
        have lv := (q _).mpr rfl
        obtain ⟨w', g', e'⟩ := level_keeps (k := 0) (by rw [← cons]; exact w) (by rw [← cons]; exact good) lv
        obtain ⟨c, b, run', v, q'⟩ := ih n deeper s' waiting (by omega) (by omega) w' (by rw [val]; exact g') (by rw [val]; exact e')
        rw [val] at q'
        refine ⟨c, b, by rw [iterate, step]; exact run', v, fun b' => ⟨fun h => ?_, fun h => .next lv ((q' b').mpr h)⟩⟩
        cases h with
        | err h => cases (q _).mp h
        | next h g => cases (q _).mp h; exact (q' b').mp g

theorem levels_wide {file base p3 k} : ∀ {depth s ds o}, Levels file base p3 depth s ds o → ∀ s', o = .Ok s' → Wide s (levelBudget ds + k) →
    (∀ d ∈ ds, Good (depth + 1) d) → Wide s' k := by
  intro depth s ds o h
  induction h with
  | nil => intro s' e w _; cases e; exact w.less (by omega)
  | err _ => intro s' e; cases e
  | next h _ ih => intro s' e w g; obtain ⟨w, g, _⟩ := level_keeps w g h; exact ih s' e w g

theorem waiting_start {p : Text} {f r n w k} (h : Nested (alloc.vec.Vec.new _) p f r n (.Ok w)) {s : Schema} (fit : Fit r)
    (hp : p.val.length ≤ 16777217) (wide : Wide s (allCostAt n r.fields.val + k)) :
    Wide s (levelBudget w.val + k) ∧ ∀ d ∈ w.val, Good 1 d := by
  have := nested_budget h
  exact ⟨wide.less (by simp [levelBudget] at this ⊢; omega), nested_good h fit (by omega) (by simp)⟩

theorem nest_gives {file base p3} {s : Schema} {ds : Vec Declaration} (depth : Std.Usize) (zero : depth.val = 0) (w : Wide s (levelBudget ds.val))
    (good : ∀ d ∈ ds.val, Good 1 d) :
    Gives Settled (descriptor.schema.fields.Schema.read_types_loop s file base p3 ds depth) (Levels file base p3 0 s ds.val) := by
  have := levels_gives (file := file) (base := base) (p3 := p3) 64 (UScalarTy.Usize.size - depth.val) depth s ds (by omega)
    (by rw [zero]; decide) w (by rw [zero]; exact good) (by omega)
  exact this.same fun b => by rw [zero]

theorem types_gives (file) {p : Text} {r : Record} (base p3) {s : Schema} (hp : p.val.length ≤ 16777217) (fit : Fit r)
    (w : Wide s (allCost r.fields.val)) :
    Gives Settled (descriptor.schema.fields.Schema.read_types s file p r base p3) (Types file p r base p3 s) := by
  have a := apart (a := tag 4) (b := tag 5) (c := tag 7) (d := tag 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r.fields.val
  refine tries_state (enums_gives base (tag 5) (by omega) fit (w.less (by omega))) (fun s1 h1 => ?_) (by passes)
  have w1 := enums_wide (k := allCostAt (tag 7) r.fields.val + allCostAt (tag 4) r.fields.val) h1 (w.less (by omega))
  refine tries_state (extensions_gives file base p3 (tag 7) fit (w1.less (by omega))) (fun s2 h2 => ?_) (by passes)
  have w2 := extensions_wide (k := allCostAt (tag 4) r.fields.val) h2 w1
  refine tries_state (nested_gives p base (tag 4) (by simpa using r.fields.bound)) (fun ds hds => ?_) (by passes)
  obtain ⟨w3, good⟩ := waiting_start (k := 0) hds fit hp w2
  exact nest_gives ⟨0, by decide⟩ rfl w3 good

theorem types_wide {file} {p : Text} {r : Record} {base p3 k} {s s' : Schema} (h : Types file p r base p3 s (.Ok s')) (hp : p.val.length ≤ 16777217)
    (fit : Fit r) (w : Wide s (allCost r.fields.val + k)) : Wide s' k := by
  have a := apart (a := tag 4) (b := tag 5) (c := tag 7) (d := tag 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r.fields.val
  obtain ⟨_, h1, h⟩ := Then.ok h
  obtain ⟨_, h2, h⟩ := Then.ok h
  obtain ⟨ds, h3, h⟩ := Then.ok h
  have w1 := enums_wide (k := allCostAt (tag 7) r.fields.val + (allCostAt (tag 4) r.fields.val + k)) h1 (w.less (by omega))
  obtain ⟨w3, good⟩ := waiting_start (k := k) h3 fit hp (extensions_wide h2 w1)
  exact levels_wide h _ rfl w3 good

end AuthzProof.SchemaRules
