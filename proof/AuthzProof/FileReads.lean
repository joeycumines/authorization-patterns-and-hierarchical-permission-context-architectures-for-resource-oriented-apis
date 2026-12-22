module
public import AuthzProof.ImportReads

/-! Decoding a descriptor set gives exactly the schema it declares, or the first thing wrong with it. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.SchemaDecodeExact (FileMeaning RevisionMeaning FeaturesFileMeaning)
open AuthzProof.SchemaTotalBound (allCost allCostAt)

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

theorem revision_gives (r : Record) : Gives Eq (descriptor.schema.files.revision r) (RevisionMeaning r) :=
  of_iff ((SchemaDecodeExact.revision_total r).imp fun _ h => h.1) (SchemaDecodeExact.revision_exact r)

theorem base_gives {o : Record} (p3) (fit : Fit o) : Gives Eq (descriptor.schema.fields.Features.file o p3) (FeaturesFileMeaning o p3) :=
  of_iff ((SchemaDecodeExact.features_file_total o p3 fit.room).imp fun _ h => h.1) (SchemaDecodeExact.features_file_exact o p3 fit.room)

theorem first_some {α : Type} {p : α → Prop} {xs : List α} {o}
    (h : Scan.Lookup p xs o) : o.isSome = true ↔ ∃ x ∈ xs, p x := by
  cases o with
  | none => exact ⟨Bool.noConfusion, fun ⟨x,mem,hx⟩ => (h x mem hx).elim⟩
  | some x =>
    rw [Scan.Lookup] at h
    exact ⟨fun _ => ⟨x,h.mem,h.1⟩,fun _ => rfl⟩

theorem string_test (s t : Str) :
    Str.eq s t = .ok (decide (s.bytes.val = t.bytes.val)) := by
  by_cases h : s.bytes.val = t.bytes.val <;> simp [Str.eq,h]

theorem matched (b : Bool) (k : Bool → Result γ) :
    (if b then Result.ok true >>= k else Result.ok false >>= k) = k b := by cases b <;> rfl

theorem metamodel_gives (f : descriptor.schema.File) (r : Record) :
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
  refine tries (kids_gives r _) (fun ds _ => ?_) (by passes)
  refine each (body := fun x => descriptor.schema.files.File.check_metamodel_loop.body x.1 x.2)
    (fun xs v => v.val.length + xs.length < UScalarTy.Usize.size) (fun names _ => ?_)
    (fun d ds names inv => ⟨?_, ?_⟩) _ _ (by simpa using ds.bound)
  · obtain ⟨c, b, e, v, q⟩ := of_iff ((SchemaDecodeFilesImportsExact.check_metamodel_names_total names).imp fun _ h => h.1)
      (SchemaDecodeFilesImportsExact.check_metamodel_names_exact names)
    exact known rfl (known e ⟨_, _, rfl, .done v, q⟩)
  · refine known rfl (tries (local_gives d) (fun name _ => known (containsString _ _) (pick_known (fun _ => ret (.err rfl)) fun _ => ?_)) (by passes))
    refine push_gives ?_ fun w _ => ret .on
    simp only [List.length_cons] at inv ⊢; omega
  · intro s' h
    obtain ⟨_, _, h⟩ := Then.ok h
    rcases h with ⟨_, h⟩ | ⟨_, w, hw, e⟩
    · cases h
    · cases e; rw [hw]; simp at inv ⊢; omega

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
  obtain ⟨o, eo, first⟩ := Lookup.file s f.name
  refine known eo (pick_iff (first_some first) (fun _ => ret .err) fun _ => ?_)
  refine known rfl (known (string_test _ _) ?_)
  open_join test
  rw [matched]
  unfold test
  refine pick_iff (by rw [decide_eq_true_iff]; exact Iff.rfl) (fun _ => ?_) fun _ => ?_
  · refine tries (metamodel_gives f r) (fun _ _ => push_gives ?_ fun v _ => ret .ok) (by passes)
    have := w.files; exact room (by omega)
  · refine tries (revision_gives r) (fun p3 _ => ?_) (by passes)
    refine tries (base_gives p3 ho) (fun base _ => ?_) (by passes)
    refine tries_state (types_gives _ base p3 hp fit (w.less (by omega))) (fun s1 h1 => ?_) (by passes)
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
  rcases h with ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
  · cases h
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

/-! ## The set -/

/-- Whatever bytes are given, decoding returns the schema they declare, or the first thing wrong with them. -/
theorem decode_gives (bytes : Slice Std.U8) (tags : descriptor.extensions.AuthzExtensions) : Gives Eq (descriptor.schema.Schema.decode bytes tags) (Declares bytes tags) := by
  refine tries (parse_gives bytes) (fun set hset => ?_) (by passes)
  refine known rfl ?_
  have ⟨most, cost⟩ := parse_cost hset
  refine each (body := fun x => descriptor.schema.Schema.decode_loop.body x.1 x.2) (fun xs s => Wide s (allCost xs)) (fun s _ => ?_)
    (fun f fs s w => ⟨?_, ?_⟩) _ _ ?_
  · refine known rfl ?_
    have rule : Pick (Complete s.files.val) (Ok s) (Refuse .InvalidImport) =
        Then (Pick (Complete s.files.val) (Ok ()) (Refuse .InvalidImport)) fun _ => Ok s := by simp only [then_pick, then_ok', then_refuse]
    rw [rule]
    exact tries (imports_gives s) (fun _ _ => ret (.done rfl)) fun e => ⟨_, rfl, .done rfl⟩
  · rw [SchemaTotalBound.allCost_cons] at w
    refine known rfl (known (Record.payload f _) ?_)
    obtain ⟨number, value⟩ := f
    cases value with
    | Bytes data =>
      refine pick_iff (by simp [Record.Payload]) (fun _ => ?_) fun _ => ret .on
      refine known rfl ?_
      rw [← then_self (FileDecl s data)]
      refine tries_state (file_gives (w.less ?_)) (fun s' _ => ret .on) (by passes)
      simp [SchemaTotalBound.fieldCost]; omega
    | _ => exact becomes (ite_eq_right (by simp [Record.Payload])) (ret .on)
  · intro s' h
    rw [SchemaTotalBound.allCost_cons] at w
    obtain ⟨number, value⟩ := f
    cases value with
    | Bytes data =>
      rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · exact file_wide h (w.less (by simp [SchemaTotalBound.fieldCost]; omega))
      · cases h; exact w.less (by omega)
    | _ => cases h; exact w.less (by omega)
  · constructor <;> simp <;> omega

theorem decode_exact (bytes : Slice Std.U8) (tags : descriptor.extensions.AuthzExtensions) (out : Ans Schema) :
    descriptor.schema.Schema.decode bytes tags = .ok out ↔ Declares bytes tags out :=
  (decode_gives bytes tags).iff out

#print axioms decode_exact
end AuthzProof.SchemaRules
