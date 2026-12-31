module
public import AuthzProof.ImportLinks

/-! Reading one file of a descriptor set gives exactly what it declares. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.SchemaDecodeExact (FileMeaning InheritMeaning)
open AuthzProof.SchemaDecodeFieldsExact (integerVal)
open AuthzProof.SchemaTotalBound (allCost allCostAt)
open AuthzProof.MetamodelNames (CheckMetamodelNamesMeaning)

namespace AuthzProof.SchemaRules
open Gives DescriptorSize
variable {γ : Type}

theorem parse_gives (bytes : Slice Std.U8) : Gives Eq (descriptor.record.Record.parse bytes) (DescriptorFrames.RecordParse.Meaning bytes) :=
  of_iff ((DescriptorFrames.RecordParse.total bytes).imp fun _ h => h.1) (DescriptorFrames.RecordParse.exact bytes)

theorem parse_cost {bytes : Slice Std.U8} {r} (h : DescriptorFrames.RecordParse.Meaning bytes (.Ok r)) :
    bytes.val.length ≤ 16777216 ∧ allCost r.fields.val ≤ bytes.val.length :=
  SchemaTotalBound.record_parse_bound (((parse_gives bytes).iff _).mpr h)

theorem Fit.room {r : Record} (fit : Fit r) : DescriptorFrames.RecordMerged.allBytes r.fields.val < UScalarTy.Usize.size := by
  rw [merged_bytes]; exact Nat.lt_of_le_of_lt fit.bytes (by decide)

theorem header_gives {r : Record} (fit : Fit r) : Gives Eq (descriptor.schema.files.File.read r) (FileMeaning r) := by
  have cap : SchemaDecodeExact.importWeight r.fields.val < UScalarTy.Usize.size := by
    rw [SchemaDecodeExact.importWeight_eq, merged_bytes]
    have := count_le r.fields.val; have := fit.bytes; unfold Fit at fit
    exact Nat.lt_of_le_of_lt (show _ ≤ 33554432 by omega) (by decide)
  exact of_iff ((SchemaDecodeExact.file_read_total r cap fit.room).imp fun _ h => h.1)
    (SchemaDecodeExact.file_read_exact r cap fit.room)

theorem header_fit {r : Record} {f} (fit : Fit r) (h : FileMeaning r (.Ok f)) : f.package.bytes.val.length ≤ 16777217 ∧ Fit f.options := by
  cases h with
  | success m1 m2 valid m3 m10 m11 m15 m8 =>
    exact ⟨Nat.le_succ_of_le (string_fact (((string_gives r _).iff _).mpr m2) fit.small), merged_fit fit m8⟩

theorem base_gives {o : Record} (language) (fit : Fit o) :
    Gives Eq (descriptor.schema.fields.Features.file o language) (InheritMeaning (defaults language) o (tag 50)) := by
  cases language <;>
    exact of_iff ((SchemaDecodeExact.inherit_total _ o _ fit.room).imp fun _ h => h.1) (SchemaDecodeExact.inherit_exact _ o _ fit.room)

theorem string_test (s t : Str) :
    Str.eq s t = .ok (decide (s.bytes.val = t.bytes.val)) := by
  by_cases h : s.bytes.val = t.bytes.val <;> simp [Str.eq,h]

theorem language_gives (r : Record) : Gives Eq (descriptor.schema.files.revision r) (Language r) := by
  refine tries (string_gives r _) (fun word _ => known (integer_known r _) ?_) (by passes)
  cases integerVal r (tag 14) with
  | none =>
    refine becomes ?_ (pick (fun _ => ret rfl) fun _ => pick (fun _ => ret rfl) fun _ => refuses _)
    simp only [textIsEmpty, string_test, alloc.string.String.as_str, Aeneas.Bounded.bind_ok]
    by_cases empty : word.bytes.val = [] <;> by_cases two : word.bytes.val = syntaxes.1 <;>
      simp [empty, two] <;> simp_all [syntaxes] <;> rfl
  | some edition =>
    have low : (⟨1000, by decide⟩ : Std.U64) ≤ edition ↔ 1000 ≤ edition.val := Iff.rfl
    have high : edition ≤ (⟨1002, by decide⟩ : Std.U64) ↔ edition.val ≤ 1002 := Iff.rfl
    refine becomes ?_ (pick (fun _ => ret rfl) fun _ => refuses _)
    simp only [low, high, string_test, alloc.string.String.as_str, Aeneas.Bounded.bind_ok]
    by_cases a : 1000 ≤ edition.val <;> by_cases b : edition.val ≤ 1002 <;> simp [a, b, syntaxes]

theorem matched (b : Bool) (k : Bool → Result γ) :
    (if b then Result.ok true >>= k else Result.ok false >>= k) = k b := by cases b <;> rfl

theorem metamodel_gives (f : descriptor.schema.File) {r : Record} (fit : Fit r) :
    Gives Eq (descriptor.schema.files.File.check_metamodel f r) (Metamodel f r) := by
  obtain ⟨b6, e6, h6⟩ := has_known r (tag 6)
  obtain ⟨b7, e7, h7⟩ := has_known r (tag 7)
  conv => arg 3; unfold Metamodel; simp only [pick_or]
  refine known rfl (known (string_test _ _) ?_)
  open_join test
  rw [matched]
  unfold test
  refine pick_not (by rw [decide_eq_true_iff, Classical.not_not]; exact Iff.rfl) (fun _ => refuses _) fun _ => ?_
  refine known (empty_known _) (pick_not (by simp) (fun _ => refuses _) fun _ => ?_)
  refine known (empty_known _) (pick_not (by simp) (fun _ => refuses _) fun _ => known e6 ?_)
  refine pick_iff h6 (fun _ => refuses _) fun _ => known e7 (pick_iff h7 (fun _ => refuses _) fun _ => ?_)
  obtain ⟨none, start, empty⟩ := lists_nothing
  refine known start (tries (kids_gives r _) (fun ds hds => ?_) (by passes))
  refine known rfl ?_
  refine each_as (body := fun x => descriptor.schema.files.File.check_metamodel_loop.body x.1 x.2)
    (fun xs t (v : Vec Str) => Tabled t v.val ∧ 2 * (v.val.length + xs.length) < UScalarTy.Usize.size ∧ ∀ d ∈ xs, Fit d)
    (fun t names inv => ?_) (fun d ds t names inv => ?_) ds.val none (alloc.vec.Vec.new _) ⟨empty, ?_, kids_fit fit hds⟩
  · refine known rfl (known (MetamodelNames.describes_exact inv.1) ?_)
    by_cases h : MetamodelNames.MetamodelNamesPresent names
    · exact ⟨_, .Ok (), by simp [h], .done rfl, fun o => by cases o <;> simp [CheckMetamodelNamesMeaning, h]⟩
    · exact ⟨_, .Err .InvalidMetamodel, by simp [h], .done rfl, fun o => by cases o <;> simp [CheckMetamodelNamesMeaning, h]⟩
  · obtain ⟨lists, room, fits⟩ := inv
    simp only [List.length_cons] at room
    refine known rfl (tries (local_gives d) (fun name hn => ?_) (by passes))
    refine adding_gives lists (by omega) (local_short (fits d (by simp)) hn) (by passes) fun t' lists' _ => ?_
    refine adds_ghost (by omega) fun w hw => ret (.on ⟨by rw [hw]; exact lists', by rw [hw]; simp; omega, fun d m => fits d (by simp [m])⟩)
  · have := kids_count hds
    have : allCostAt (tag 4) r.fields.val ≤ 16777216 := Nat.le_trans (SchemaTotalBound.allCostAt_le_allCost ..) fit
    exact Nat.lt_of_le_of_lt (show _ ≤ 33554432 by simp; omega) (by decide)

/-! ## One file -/

theorem parts (fs : List wire.Field) :
    allCostAt (tag 4) fs + allCostAt (tag 5) fs + allCostAt (tag 7) fs + allCostAt (tag 6) fs ≤ allCost fs :=
  apart (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fs

theorem file_gives {s : Schema} {bytes : Slice Std.U8} (w : Wide s (bytes.val.length + 1)) :
    Gives Settled (descriptor.schema.files.Schema.read_file s bytes) (FileDecl s bytes) := by
  refine tries (parse_gives bytes) (fun r hr => ?_) (by passes)
  have ⟨most, cost⟩ := parse_cost hr
  have fit : Fit r := Nat.le_trans cost most
  have split := parts r.fields.val
  refine tries (header_gives fit) (fun f hf => ?_) (by passes)
  have ⟨hp, ho⟩ := header_fit fit hf
  refine known rfl (known (string_test _ _) ?_)
  open_join test
  rw [matched]
  unfold test
  refine pick_iff (by rw [decide_eq_true_iff]; exact Iff.rfl) (fun _ => ?_) fun _ => ?_
  · refine tries (metamodel_gives f fit) (fun _ _ => push_gives ?_ fun v _ => ret .ok) (by passes)
    have := w.files; exact room (by omega)
  · refine tries (language_gives r) (fun language _ => ?_) (by passes)
    refine tries (base_gives language ho) (fun base _ => ?_) (by passes)
    dsimp -zeta only
    open_join rest
    refine becomes (y := rest (isProto3 language)) (by cases language <;> rfl) ?_
    unfold rest
    refine tries_state (types_gives _ base _ hp fit (w.less (by omega))) (fun s1 h1 => ?_) (by passes)
    have w1 := types_wide (k := allCostAt (tag 6) r.fields.val + 1) h1 hp fit (w.less (by omega))
    refine tries_state (services_gives _ (by omega) fit (w1.less (by omega))) (fun s2 h2 => ?_) (by passes)
    have w2 := services_wide (k := 1) h2 w1
    exact push_gives (Nat.lt_of_le_of_lt w2.files (by decide)) fun v _ => ret .ok

theorem file_wide {s s' : Schema} {bytes : Slice Std.U8} {k} (h : FileDecl s bytes (.Ok s')) (w : Wide s (bytes.val.length + 1 + k)) : Wide s' k := by
  obtain ⟨r, hr, h⟩ := Then.ok h
  have ⟨most, cost⟩ := parse_cost hr
  have fit : Fit r := Nat.le_trans cost most
  have split := parts r.fields.val
  obtain ⟨f, hf, h⟩ := Then.ok h
  have ⟨hp, _⟩ := header_fit fit hf
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, v, hv, e⟩ := Then.ok h
    cases e
    obtain ⟨_, _, _, _, _⟩ := w
    constructor <;> simp [hv] <;> omega
  · obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, h1, h⟩ := Then.ok h
    obtain ⟨_, h2, v, hv, e⟩ := Then.ok h
    cases e
    have w1 := types_wide (k := allCostAt (tag 6) r.fields.val + (1 + k)) h1 hp fit (w.less (by omega))
    have w2 := services_wide (k := 1 + k) h2 w1
    obtain ⟨_, _, _, _, _⟩ := w2
    constructor <;> simp [hv] <;> omega

theorem then_self {α : Type} (P : Ans α → Prop) : Then P Ok = P := by
  funext o; apply propext; constructor
  · rintro (⟨a, p, rfl⟩ | ⟨e, p, rfl⟩) <;> exact p
  · intro p; cases o with
    | Ok a => exact .inl ⟨a, p, rfl⟩
    | Err e => exact .inr ⟨e, p, rfl⟩

end AuthzProof.SchemaRules
