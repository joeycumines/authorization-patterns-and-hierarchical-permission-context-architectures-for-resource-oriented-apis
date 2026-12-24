module
public import AuthzProof.SchemaRules
public import AuthzProof.DescriptorLimits
public import AuthzProof.SchemaOptionsBound

/-! Reading a descriptor set gives exactly the schema it declares. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.SchemaDecodeExact (Qualified InheritMeaning)
open AuthzProof.SchemaDecodeFieldsExact (integerVal numberVal)

namespace AuthzProof.SchemaRules
open Gives DescriptorSize
variable {γ : Type}

/-! ## Laws for the pieces -/

theorem push_gives {V : γ → β → Prop} {v : Vec α} {x} {K : Vec α → β → Prop} {g : Vec α → Result γ}
    (room : v.val.length + 1 < UScalarTy.Usize.size) (h : ∀ w : Vec α, w.val = v.val ++ [x] → Gives V (g w) (K w)) :
    Gives V (alloc.vec.Vec.push v x >>= g) (Adds v x K) := by
  have e := alloc.vec.Vec.push_of_lt v x room
  refine known e ((h _ (alloc.vec.Vec.push_eq_ok_iff.mp e)).same fun b => ⟨?_, fun h => ⟨_, alloc.vec.Vec.push_eq_ok_iff.mp e, h⟩⟩)
  rintro ⟨w, hw, k⟩
  cases Result.ok.inj ((alloc.vec.Vec.push_eq_ok_iff.mpr hw).symm.trans e); exact k

/-- A list the rule extends and the code does not keep. -/
theorem adds_ghost {V : γ → β → Prop} {v : Vec α} {x : α} {K : Vec α → β → Prop} {c : Result γ}
    (room : v.val.length + 1 < UScalarTy.Usize.size) (h : ∀ w : Vec α, w.val = v.val ++ [x] → Gives V c (K w)) : Gives V c (Adds v x K) := by
  let w : Vec α := ⟨v.val ++ [x], by simpa using room⟩
  refine (h w rfl).same fun b => ⟨?_, fun k => ⟨w, rfl, k⟩⟩
  rintro ⟨u, hu, k⟩
  cases Slice.val_inj (hu.trans (show v.val ++ [x] = w.val from rfl)); exact k

theorem named_gives {V : γ → Ans β → Prop} {p n : Str} {K : Str → Ans β → Prop} {g : Str → Result γ}
    (room : p.bytes.val.length + 1 + n.bytes.val.length < UScalarTy.Usize.size) (h : ∀ full, Qualified p n full → Gives V (g full) (K full)) :
    Gives V (descriptor.qualified p n >>= g) (Named p n K) := by
  obtain ⟨full, e, q⟩ := SchemaDecodeExact.qualified_total p n room
  refine known e ((h _ q).same fun b => ⟨?_, fun h => ⟨_, q, h⟩⟩)
  rintro ⟨w, hw, k⟩; cases hw.unique q; exact k

/-- A name the code already has need not be made again. -/
theorem named_known {V : γ → Ans β → Prop} {p n : Str} {K : Str → Ans β → Prop} {x : Result γ}
    (room : p.bytes.val.length + 1 + n.bytes.val.length < UScalarTy.Usize.size) (h : ∀ full, Qualified p n full → Gives V x (K full)) :
    Gives V x (Named p n K) := by
  obtain ⟨full, _, q⟩ := SchemaDecodeExact.qualified_total p n room
  exact (h _ q).same fun b => ⟨fun ⟨w, hw, k⟩ => by cases hw.unique q; exact k, fun h => ⟨_, q, h⟩⟩

theorem kids_gives (r n) : Gives Eq (descriptor.record.Record.messages r n) (Kids r n) :=
  of_iff ((SchemaDecodeFieldsExact.record_messages_total r n).imp fun _ h => h.1) (SchemaDecodeFieldsExact.record_messages_exact r n)
theorem local_gives (r) : Gives Eq (descriptor.schema.local r) (Local r) :=
  of_iff ((SchemaDecodeFieldsExact.local_total r).imp fun _ h => h.1) (SchemaDecodeFieldsExact.local_exact r)
theorem type_gives (r n) : Gives Eq (descriptor.schema.type_name r n) (TypeName r n) :=
  of_iff ((SchemaDecodeFieldsExact.type_name_total r n).imp fun _ h => h.1) (SchemaDecodeFieldsExact.type_name_exact r n)

/-! ## Names in a table -/

/-- The table holds these names in order. -/
def Tabled (t : descriptor.schema.table.Table) (ns : List Str) : Prop := NameTables.Numbers t (NameTables.spellings id ns)

theorem lists_nothing : ∃ t, descriptor.schema.table.Table.new = .ok t ∧ Tabled t [] := NameTables.nothing

theorem spelled_mem {n : Str} {ns : List Str} : n.bytes.val ∈ NameTables.spellings id ns ↔ n ∈ ns := by
  refine ⟨fun m => ?_, fun m => List.mem_map.mpr ⟨n, m, rfl⟩⟩
  obtain ⟨x, m, e⟩ := List.mem_map.mp m
  exact NameTables.spelled_alike e ▸ m

/-- Adding a name refuses one that is there. -/
theorem adding_gives {V : γ → Ans β → Prop} {t ns} {n : Str} {e} {K : Ans β → Prop} {g : core.result.Result Unit descriptor.RegistrationError × descriptor.schema.table.Table → Result γ}
    (h : Tabled t ns) (room : 2 * ns.length + 1 < UScalarTy.Usize.size) (short : Short n)
    (off : ∀ t, ∃ r, g (.Err e, t) = .ok r ∧ V r (.Err e)) (on : ∀ t', Tabled t' (ns ++ [n]) → n ∉ ns → Gives V (g (.Ok (), t')) K) :
    Gives V (descriptor.schema.add_name t n e >>= g) (Pick (n ∈ ns) (Refuse e) K) := by
  by_cases old : n ∈ ns
  · obtain ⟨r, run, v⟩ := off t
    rw [pick_true old]
    exact known (NameTables.add_known h n e (spelled_mem.mpr old)) ⟨r, _, run, v, fun _ => Iff.rfl⟩
  · have fits : Table.Short n.bytes.val := by
      have : n.bytes.val.length ≤ 16777216 := short
      exact Nat.lt_of_le_of_lt (show _ ≤ 9 * 16777217 by omega) (by decide)
    obtain ⟨t', run, h'⟩ := NameTables.add_new h n e (fun m => old (spelled_mem.mp m)) (by simpa using room) fits
    rw [pick_false old]
    exact known run (on t' (by simpa [Tabled, NameTables.spellings] using h') old)

theorem merged_bytes (fs : List wire.Field) : DescriptorFrames.RecordMerged.allBytes fs = SchemaTotalBound.allBytes fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => rw [SchemaTotalBound.allBytes_cons, ← ih]; rfl

/-! ## Sizes -/

/-- A record that came from a descriptor. -/
def Fit (r : Record) : Prop := SchemaTotalBound.allCost r.fields.val ≤ 16777216

theorem Fit.bytes {r} (h : Fit r) : SchemaTotalBound.allBytes r.fields.val ≤ 16777216 :=
  Nat.le_trans (SchemaTotalBound.allBytes_le_allCost _) h
theorem Fit.small {r} (h : Fit r) : Small r := fun f mem b v => by
  have := cost_le mem
  have : SchemaTotalBound.fieldCost f = 2 + b.val.length := by simp [SchemaTotalBound.fieldCost, v]
  have := h; unfold Fit at this; unfold DescriptorSize.limit; omega

theorem merged_gives {r} (n) (fit : Fit r) : Gives Eq (descriptor.record.Record.merged r n) (Merged r n) := by
  have room : DescriptorFrames.RecordMerged.allBytes r.fields.val < UScalarTy.Usize.size := by
    rw [merged_bytes]; exact Nat.lt_of_le_of_lt fit.bytes (by decide)
  exact of_iff ((SchemaDecodeFieldsExact.record_merged_total r n room).imp fun _ h => h.1)
    (SchemaDecodeFieldsExact.record_merged_exact r n room)

theorem merged_fit {r o : Record} {n} (fit : Fit r) (h : Merged r n (.Ok o)) : Fit o :=
  Nat.le_trans (SchemaOptionsBound.record_merged_allCost_le (((merged_gives n fit).iff _).mpr h)) fit.bytes

theorem kids_fit {r : Record} {n ds} (fit : Fit r) (h : Kids r n (.Ok ds)) : ∀ d ∈ ds.val, Fit d := fun d mem =>
  Nat.le_trans (SchemaOptionsBound.record_messages_allCost_le (((kids_gives r n).iff _).mpr h) d mem) fit.bytes
theorem kids_count {r : Record} {n ds} (h : Kids r n (.Ok ds)) : ds.val.length ≤ SchemaTotalBound.allCostAt n r.fields.val :=
  SchemaTotalBound.record_messages_count (((kids_gives r n).iff _).mpr h)

theorem local_short {r : Record} {t} (fit : Fit r) (h : Local r (.Ok t)) : Short t :=
  local_fact (((local_gives r).iff _).mpr h) fit.small

theorem inherit_gives (f : Features) {o : Record} (n) (fit : Fit o) :
    Gives Eq (descriptor.schema.fields.Features.inherit f o n) (InheritMeaning f o n) := by
  have room : DescriptorFrames.RecordMerged.allBytes o.fields.val < UScalarTy.Usize.size := by
    rw [merged_bytes]; exact Nat.lt_of_le_of_lt fit.bytes (by decide)
  exact of_iff ((SchemaDecodeExact.inherit_total f o n room).imp fun _ h => h.1) (SchemaDecodeExact.inherit_exact f o n room)

/-- A schema with room for `k` more declarations of any kind. -/
structure Wide (s : Schema) (k : Nat) : Prop where
  files : s.files.val.length + k ≤ 1099511627776
  messages : s.messages.val.length + k ≤ 1099511627776
  enums : s.enums.val.length + k ≤ 1099511627776
  services : s.services.val.length + k ≤ 1099511627776
  extensions : s.extensions.val.length + k ≤ 1099511627776

theorem Wide.less {s k j} (h : Wide s k) (le : j ≤ k) : Wide s j := by
  obtain ⟨_, _, _, _, _⟩ := h; constructor <;> omega

theorem room (h : n ≤ 1099511627776) : n + 1 < UScalarTy.Usize.size :=
  Nat.lt_of_le_of_lt (Nat.succ_le_succ h) (by decide)

/-- What every turn keeps is true at the end. -/
theorem Goes.keeps {step : σ → α → Ans σ → Prop} (Inv : List α → σ → Prop)
    (turn : ∀ x xs s s', Inv (x :: xs) s → step s x (.Ok s') → Inv xs s') {xs : List α} {s t : σ} (inv : Inv xs s)
    (h : Goes step Ok s xs (.Ok t)) : Inv [] t := by
  generalize e : (core.result.Result.Ok t : Ans σ) = r at h
  induction h with
  | nil h => cases h; cases e; exact inv
  | err _ => cases e
  | on h _ ih => exact ih (turn _ _ _ _ inv h) e

/-! ## Enums -/

/-- Close the branch that passes an error on. -/
macro "passes" : tactic => `(tactic| first
  | exact fun e => ⟨_, rfl, rfl⟩
  | exact fun e => ⟨_, rfl, .err rfl⟩
  | exact fun e => ⟨_, rfl, .err .err⟩
  | exact fun e => ⟨_, rfl, .err⟩
  | exact fun e s => ⟨_, rfl, rfl⟩
  | exact fun e s => ⟨_, rfl, .err rfl⟩
  | exact fun e s => ⟨_, rfl, .err .err⟩
  | exact fun e s => ⟨_, rfl, .err⟩)

theorem integer_known (r n) : descriptor.record.Record.integer r n = .ok (integerVal r n) := SchemaDecodeFieldsExact.integer_value r n
theorem number_known (r n) : descriptor.record.Record.number r n = .ok (numberVal r n) := SchemaDecodeFieldsExact.number_value r n
theorem pick_known {V : γ → β → Prop} {p : Prop} [Decidable p] {x y : Result γ} {P Q : β → Prop}
    (hx : p → Gives V x P) (hy : ¬ p → Gives V y Q) : Gives V (if decide p = true then x else y) (Pick p P Q) := by
  by_cases h : p
  · simpa [h] using (pick (p := p) hx hy)
  · simpa [h] using (pick (p := p) hx hy)

theorem Then.ok {P : core.result.Result α ε → Prop} {Q : α → core.result.Result β ε → Prop} {b} (h : Then P Q (.Ok b)) :
    ∃ a, P (.Ok a) ∧ Q a (.Ok b) := by
  rcases h with h | ⟨_, _, h⟩
  · exact h
  · cases h

theorem empty_known (v : Vec α) : alloc.vec.Vec.is_empty v = .ok (decide (v.val = [])) := by
  simp [alloc.vec.Vec.is_empty]
  cases v.val <;> simp

theorem values_gives (d : Record) : Gives Eq (descriptor.schema.fields.enum_values d) (EnumValues d) := by
  refine tries (kids_gives d _) (fun ds _ => ?_) (by passes)
  refine each (body := fun x => descriptor.schema.fields.enum_values_loop.body x.1 x.2)
    (fun xs vs => vs.val.length + xs.length < UScalarTy.Usize.size) (fun vs _ => ?_) (fun d ds vs inv => ⟨?_, ?_⟩) _ _ (by simpa using ds.bound)
  · refine known rfl (known (empty_known vs) ?_)
    exact pick_known (fun _ => ret (.done rfl)) fun _ => ret (.done rfl)
  · refine known rfl (known (integer_known d _) ?_)
    unfold EnumValue
    cases integerVal d (tag 2) with
    | none => exact ret (.err rfl)
    | some n =>
      refine tries (local_gives d) (fun name _ => known rfl (push_gives ?_ fun w _ => ret .on)) (by passes)
      simp only [List.length_cons] at inv ⊢; omega
  · intro s' h
    unfold EnumValue at h
    cases e : integerVal d (tag 2) <;> rw [e] at h
    · cases h
    · obtain ⟨_, _, w, hw, e⟩ := Then.ok h
      cases e; rw [hw]; simp at inv ⊢; omega

theorem named_room {p n : Str} (hp : p.bytes.val.length ≤ 4294967296) (hn : Short n) :
    p.bytes.val.length + 1 + n.bytes.val.length < UScalarTy.Usize.size := by
  have : n.bytes.val.length ≤ 16777216 := hn
  exact Nat.lt_of_le_of_lt (show _ ≤ 8589934592 by omega) (by decide)

/-- A declaration that only adds one enum. -/
theorem enum_wide {p b s d s' k} (h : EnumDecl p b s d (.Ok s')) (w : Wide s (k + 1)) : Wide s' k := by
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, v, hv, e⟩ := Then.ok h
  cases e
  obtain ⟨_, _, _, _, _⟩ := w
  constructor <;> simp [hv] <;> omega

theorem enums_gives {p : Str} (b : Features) {r : Record} (n) {s : Schema} (hp : p.bytes.val.length ≤ 4294967296) (fit : Fit r)
    (w : Wide s (SchemaTotalBound.allCostAt n r.fields.val)) :
    Gives Settled (descriptor.schema.fields.Schema.read_enums s p r n b) (Enums p b r n s) := by
  refine tries (kids_gives r n) (fun ds hds => ?_) (by passes)
  refine each (body := fun x => descriptor.schema.fields.Schema.read_enums_loop.body p b x.1 x.2)
    (fun xs s => Wide s xs.length ∧ ∀ d ∈ xs, Fit d) (fun s _ => ?_) (fun d ds s inv => ⟨?_, ?_⟩) _ _
    ⟨w.less (kids_count hds), kids_fit fit hds⟩
  · exact known rfl (ret (.done .ok))
  · have fit := inv.2 d (by simp)
    refine known rfl (tries (local_gives d) (fun name hn => named_gives (named_room hp (local_short fit hn)) fun full _ => ?_) (by passes))
    refine tries (merged_gives _ fit) (fun o ho => ?_) (by passes)
    refine tries (inherit_gives b _ (merged_fit fit ho)) (fun f _ => ?_) (by passes)
    refine tries (values_gives d) (fun vs _ => push_gives ?_ fun v _ => ret .on) (by passes)
    have := inv.1.enums; simp only [List.length_cons] at this; exact room (by dsimp only; omega)
  · exact fun s' h => ⟨enum_wide h inv.1, fun d m => inv.2 d (by simp [m])⟩

theorem enums_wide {p b r n s s' k} (h : Enums p b r n s (.Ok s')) (w : Wide s (SchemaTotalBound.allCostAt n r.fields.val + k)) :
    Wide s' k := by
  obtain ⟨ds, hds, h⟩ := Then.ok h
  have := Goes.keeps (fun xs s => Wide s (xs.length + k))
    (fun d ds s s' inv h => enum_wide h (inv.less (by simp; omega))) (w.less (by have := kids_count hds; omega)) h
  simpa using this

/-! ## Services -/

theorem methods_gives {d : Record} (fit : Fit d) : Gives Eq (descriptor.schema.files.methods d) (Methods d) := by
  obtain ⟨none, start, empty⟩ := lists_nothing
  refine known start (tries (kids_gives d _) (fun ds hds => ?_) (by passes))
  refine each_as (body := fun x => descriptor.schema.files.methods_loop.body x.1 x.2.1 x.2.2)
    (fun xs c s => c.1 = s.1 ∧ Tabled c.2 s.2.val ∧ 2 * (s.1.val.length + xs.length) < UScalarTy.Usize.size ∧
      2 * (s.2.val.length + xs.length) < UScalarTy.Usize.size ∧ ∀ d ∈ xs, Fit d)
    (fun c s inv => ?_) (fun d ds c s inv => ?_) ds.val (alloc.vec.Vec.new _, none) (alloc.vec.Vec.new _, alloc.vec.Vec.new _)
    ⟨rfl, empty, ?_, ?_, kids_fit fit hds⟩
  · exact known rfl (inv.1 ▸ ret (.done rfl))
  · obtain ⟨methods, table⟩ := c
    obtain ⟨rfl, lists, r1, r2, fits⟩ := inv
    have fit := fits d (by simp)
    simp only [List.length_cons] at r1 r2
    refine known rfl (tries (local_gives d) (fun name hn => ?_) (by passes))
    refine adding_gives lists (by omega) (local_short fit hn) (by passes) fun t' lists' _ => ?_
    have fits2 : s.2.val.length + 1 < UScalarTy.Usize.size := by omega
    refine Gives.same (Q := _) (x := _) (?_ : Gives _ _ (Adds s.2 name _)) fun _ => Iff.rfl
    refine adds_ghost fits2 fun names hw => ?_
    refine tries (type_gives d _) (fun input _ => ?_) (by passes)
    refine tries (type_gives d _) (fun output _ => known (number_known d _) (known (number_known d _) ?_)) (by passes)
    refine tries (merged_gives _ fit) (fun o _ => push_gives (by dsimp only; omega) fun ms hm => ret (.on ?_)) (by passes)
    exact ⟨rfl, by dsimp only; rw [hw]; exact lists', by dsimp only; rw [hm]; simp; omega, by dsimp only; rw [hw]; simp; omega, fun d m => fits d (by simp [m])⟩
  all_goals
    have := kids_count hds
    have : SchemaTotalBound.allCostAt (tag 2) d.fields.val ≤ 16777216 := Nat.le_trans (SchemaTotalBound.allCostAt_le_allCost ..) fit
    exact Nat.lt_of_le_of_lt (show _ ≤ 33554432 by simp; omega) (by decide)

theorem service_wide {f p s d s' k} (h : ServiceDecl f p s d (.Ok s')) (w : Wide s (k + 1)) : Wide s' k := by
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, v, hv, e⟩ := Then.ok h
  cases e
  obtain ⟨_, _, _, _, _⟩ := w
  constructor <;> simp [hv] <;> omega

theorem services_gives (f) {p : Str} {r : Record} {s : Schema} (hp : p.bytes.val.length ≤ 4294967296) (fit : Fit r)
    (w : Wide s (SchemaTotalBound.allCostAt (tag 6) r.fields.val)) :
    Gives Settled (descriptor.schema.files.Schema.read_services s f p r) (Services f p r s) := by
  refine tries (kids_gives r _) (fun ds hds => ?_) (by passes)
  refine each (body := fun x => descriptor.schema.files.Schema.read_services_loop.body f p x.1 x.2)
    (fun xs s => Wide s xs.length ∧ ∀ d ∈ xs, Fit d) (fun s _ => known rfl (ret (.done .ok))) (fun d ds s inv => ⟨?_, ?_⟩) _ _
    ⟨w.less (kids_count hds), kids_fit fit hds⟩
  · have fit := inv.2 d (by simp)
    refine known rfl (tries (local_gives d) (fun name hn => named_gives (named_room hp (local_short fit hn)) fun full _ => ?_) (by passes))
    refine tries (methods_gives fit) (fun ms _ => ?_) (by passes)
    refine tries (merged_gives _ fit) (fun o ho => push_gives ?_ fun v _ => ret .on) (by passes)
    have := inv.1.services; simp only [List.length_cons] at this; exact room (by dsimp only; omega)
  · exact fun s' h => ⟨service_wide h inv.1, fun d m => inv.2 d (by simp [m])⟩

theorem services_wide {f p r s s' k} (h : Services f p r s (.Ok s')) (w : Wide s (SchemaTotalBound.allCostAt (tag 6) r.fields.val + k)) :
    Wide s' k := by
  obtain ⟨ds, hds, h⟩ := Then.ok h
  have := Goes.keeps (fun xs s => Wide s (xs.length + k))
    (fun d ds s s' inv h => service_wide h (inv.less (by simp; omega))) (w.less (by have := kids_count hds; omega)) h
  simpa using this
end AuthzProof.SchemaRules
