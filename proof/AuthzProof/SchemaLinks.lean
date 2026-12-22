module
public import AuthzProof.FileReads

/-! Everything a decoded schema refers to is there: each declaration's file, and each public import. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.SchemaDecodeExact (FileMeaning ImportMeaning)
open AuthzProof.SchemaTotalBound (allCost)

namespace AuthzProof.SchemaRules
open Gives DescriptorSize

/-- Every declaration is in one of the first `n` files. -/
structure Placed (n : Nat) (s : Schema) : Prop where
  messages : ∀ m ∈ s.messages.val, m.file.val < n
  services : ∀ v ∈ s.services.val, v.file.val < n
  extensions : ∀ e ∈ s.extensions.val, e.file.val < n

/-- A file whose public imports are among its imports, with no more imports or options than a descriptor has room for. -/
def Sound (f : descriptor.schema.File) : Prop :=
  (∀ i ∈ f.public_dependencies.val, i.val < f.dependencies.val.length) ∧
  f.dependencies.val.length + f.option_dependencies.val.length ≤ 33554432 ∧ Fit f.options ∧
  f.package.bytes.val.length ≤ 16777216

/-- What a decoded schema refers to is there. -/
structure Linked (s : Schema) : Prop where
  wide : Wide s 0
  few : s.files.val.length ≤ 16777216
  complete : Complete s.files.val
  sound : ∀ f ∈ s.files.val, Sound f
  placed : Placed s.files.val.length s

/-- Reading declarations leaves the files alone and places what it adds. -/
def Adding (n : Nat) (s s' : Schema) : Prop := s'.files = s.files ∧ (Placed n s → Placed n s')

theorem Adding.refl {n s} : Adding n s s := ⟨rfl, id⟩
theorem Adding.then {n s t u} (h : Adding n s t) (k : Adding n t u) : Adding n s u := ⟨k.1.trans h.1, fun p => k.2 (h.2 p)⟩

theorem enums_add {p b r t s s' n} (h : Enums p b r t s (.Ok s')) : Adding n s s' := by
  obtain ⟨ds, _, h⟩ := Then.ok h
  refine Goes.keeps (fun _ t => Adding n s t) (fun d xs t t' inv h => inv.then ?_) .refl h
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, v, _, e⟩ := Then.ok h
  cases e; exact ⟨rfl, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

theorem extensions_add {file : Std.Usize} {parent b p r t s s' n} (lt : file.val < n) (h : Extensions file parent b p r t s (.Ok s')) : Adding n s s' := by
  obtain ⟨ds, _, h⟩ := Then.ok h
  refine Goes.keeps (fun _ t => Adding n s t) (fun d xs t t' inv h => inv.then ?_) .refl h
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, v, hv, e⟩ := Then.ok h
  cases e
  refine ⟨rfl, fun ⟨a, b, c⟩ => ⟨a, b, fun e m => ?_⟩⟩
  dsimp only at m; rw [hv] at m; rcases List.mem_append.mp m with m | m
  · exact c e m
  · simp at m; subst m; exact lt

theorem services_add {file : Std.Usize} {p r s s' n} (lt : file.val < n) (h : Services file p r s (.Ok s')) : Adding n s s' := by
  obtain ⟨ds, _, h⟩ := Then.ok h
  refine Goes.keeps (fun _ t => Adding n s t) (fun d xs t t' inv h => inv.then ?_) .refl h
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, v, hv, e⟩ := Then.ok h
  cases e
  refine ⟨rfl, fun ⟨a, b, c⟩ => ⟨a, fun e m => ?_, c⟩⟩
  dsimp only at m; rw [hv] at m; rcases List.mem_append.mp m with m | m
  · exact b e m
  · simp at m; subst m; exact lt

theorem level_add {file : Std.Usize} {b p depth ds s s' w n} (lt : file.val < n) (h : Level file b p depth s ds (.Ok (s', w))) : Adding n s s' := by
  refine Goes.keeps (fun _ t => Adding n s t.1) (fun d xs t t' inv h => inv.then ?_) .refl h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, h1, h⟩ := Then.ok h
  obtain ⟨_, h2, v, hv, e⟩ := Then.ok h
  cases e
  refine ((enums_add h1).then (extensions_add lt h2)).then ⟨rfl, fun ⟨a, b, c⟩ => ⟨fun e m => ?_, b, c⟩⟩
  dsimp only at m; rw [hv] at m; rcases List.mem_append.mp m with m | m
  · exact a e m
  · simp at m; subst m; exact lt

theorem levels_add {file : Std.Usize} {b p n} (lt : file.val < n) {depth s ds o} (h : Levels file b p depth s ds o) : ∀ s', o = .Ok s' → Adding n s s' := by
  induction h with
  | nil => intro s' e; cases e; exact .refl
  | err _ => intro s' e; cases e
  | next h _ ih => intro s' e; exact (level_add lt h).then (ih s' e)

theorem types_add {file : Std.Usize} {p r b q s s' n} (lt : file.val < n) (h : Types file p r b q s (.Ok s')) : Adding n s s' := by
  obtain ⟨_, h1, h⟩ := Then.ok h
  obtain ⟨_, h2, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  exact ((enums_add h1).then (extensions_add lt h2)).then (levels_add lt h _ rfl)

/-! ## A file's header -/

theorem unpacked_within {count : Std.Usize} {bs idx r out} (h : SchemaDecodeExact.Unpacked count bs idx r out) :
    (∀ i ∈ idx, i.val < count.val) → ∀ i ∈ out, i.val < count.val := by
  induction h with
  | done _ => exact id
  | varintError _ _ => exact id
  | indexError _ _ => exact id
  | stepOk _ ok _ _ _ ih | stepErr _ ok _ _ _ ih =>
    intro all; refine ih fun i m => ?_
    rcases List.mem_append.mp m with m | m
    · exact all i m
    · simp at m; subst m; have := ok.1; have := ok.2; omega

theorem imported_within {tag : Std.U32} {count : Std.Usize} {fs idx r} (h : SchemaDecodeExact.Imported tag count fs idx r) :
    (∀ i ∈ idx, i.val < count.val) → ∀ out, r = .Ok out → ∀ i ∈ out, i.val < count.val := by
  induction h with
  | done _ => intro all out e; cases e; exact all
  | skip _ _ ih => exact ih
  | varintOk _ _ good _ ih =>
    intro all; refine ih fun i m => ?_
    rcases List.mem_append.mp m with m | m
    · exact all i m
    · simp at m; subst m; have := good.1; have := good.2; omega
  | bytesOk _ _ good _ ih => intro all; exact ih (unpacked_within good all)
  | _ => intro _ out e; cases e

theorem strings_few {r : Record} {n v} (h : Record.StringsMeaning r n (.Ok v)) : v.val.length ≤ r.fields.val.length := by
  obtain ⟨values, reads, out⟩ := h
  rw [out, reads.length_eq]; exact List.length_filter_le ..

theorem header_sound {r : Record} {f} (fit : Fit r) (h : FileMeaning r (.Ok f)) : Sound f := by
  have few := Nat.le_trans (count_le r.fields.val) fit
  cases h with
  | success m1 m2 valid m3 m10 m11 m15 m8 =>
    have := strings_few m3; have := strings_few m15
    refine ⟨?_, by dsimp only; omega, merged_fit fit m8,
      string_fact (((string_gives r _).iff _).mpr m2) fit.small⟩
    cases m10 with
    | ok h => simpa using imported_within h (by simp) _ rfl

/-! ## The set -/

theorem file_links {s s' : Schema} {bytes : Slice Std.U8} (h : FileDecl s bytes (.Ok s')) (sound : ∀ f ∈ s.files.val, Sound f)
    (placed : Placed s.files.val.length s) :
    s'.files.val.length = s.files.val.length + 1 ∧ (∀ f ∈ s'.files.val, Sound f) ∧ Placed s'.files.val.length s' := by
  obtain ⟨r, hr, h⟩ := Then.ok h
  have ⟨most, cost⟩ := parse_cost hr
  have fit : Fit r := Nat.le_trans cost most
  obtain ⟨f, hf, h⟩ := Then.ok h
  have grown : ∀ {v : Vec descriptor.schema.File}, v.val = s.files.val ++ [f] → ∀ g ∈ v.val, Sound g := by
    intro v hv g m
    rw [hv] at m; rcases List.mem_append.mp m with m | m
    · exact sound g m
    · simp at m; subst m; exact header_sound fit hf
  rcases h with ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
  · cases h
  · obtain ⟨_, _, v, hv, e⟩ := Then.ok h
    cases e
    obtain ⟨a, b, c⟩ := placed
    have len : v.val.length = s.files.val.length + 1 := by rw [hv]; simp
    exact ⟨len, grown hv, fun m h => by have := a m h; dsimp only; omega, fun m h => by have := b m h; dsimp only; omega,
      fun m h => by have := c m h; dsimp only; omega⟩
  · obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨s1, h1, h⟩ := Then.ok h
    obtain ⟨s2, h2, v, hv, e⟩ := Then.ok h
    cases e
    have lt : (alloc.vec.Vec.len s.files).val < s.files.val.length + 1 := by simp
    obtain ⟨same, place⟩ := (types_add lt h1).then (services_add lt h2)
    rw [same] at hv
    obtain ⟨a, b, c⟩ := place ⟨fun m h => Nat.lt_succ_of_lt (placed.messages m h), fun m h => Nat.lt_succ_of_lt (placed.services m h),
      fun m h => Nat.lt_succ_of_lt (placed.extensions m h)⟩
    have len : v.val.length = s.files.val.length + 1 := by rw [hv]; simp
    refine ⟨len, grown hv, ?_⟩
    dsimp only; rw [len]; exact ⟨a, b, c⟩

theorem fields_link : ∀ {fs : List wire.Field} {s s' : Schema},
    Goes SetField (fun s => Pick (Complete s.files.val) (Ok s) (Refuse .InvalidImport)) s fs (.Ok s') →
    Wide s (allCost fs) → s.files.val.length + allCost fs ≤ 16777216 → (∀ f ∈ s.files.val, Sound f) → Placed s.files.val.length s → Linked s' := by
  intro fs
  induction fs with
  | nil =>
    intro s s' h w few sound placed
    cases h with
    | nil h =>
      rcases h with ⟨c, h⟩ | ⟨_, h⟩
      · cases h; exact ⟨w.less (by omega), by omega, c, sound, placed⟩
      · cases h
  | cons f fs ih =>
    intro s s' h w few sound placed
    rw [SchemaTotalBound.allCost_cons] at w few
    cases h with
    | on h rest =>
      obtain ⟨number, value⟩ := f
      cases value with
      | Bytes data =>
        rcases h with ⟨_, h⟩ | ⟨_, h⟩
        · obtain ⟨one, sound, placed⟩ := file_links h sound placed
          exact ih rest (file_wide h (w.less (by simp [SchemaTotalBound.fieldCost]; omega)))
            (by simp [SchemaTotalBound.fieldCost] at few; omega) sound placed
        · cases h; exact ih rest (w.less (by omega)) (by omega) sound placed
      | _ => cases h; exact ih rest (w.less (by omega)) (by omega) sound placed

/-- What any descriptor bytes declare is complete. -/
theorem declared_linked {bytes : Slice Std.U8} {tags s} (h : Declares bytes tags (.Ok s)) : Linked s := by
  obtain ⟨set, hset, h⟩ := Then.ok h
  have ⟨most, cost⟩ := parse_cost hset
  refine fields_link h ?_ (by simp; omega) (by simp) ⟨by simp, by simp, by simp⟩
  constructor <;> simp <;> omega

#print axioms declared_linked
end AuthzProof.SchemaRules
