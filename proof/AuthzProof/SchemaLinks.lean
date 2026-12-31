module
public import AuthzProof.FileReads

/-! Decoding a descriptor set gives exactly the schema it declares, or the first thing wrong with it. Everything a decoded schema refers to is
there: each declaration's file, and each import. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.SchemaDecodeExact (FileMeaning ImportMeaning Qualified)
open AuthzProof.SchemaTotalBound (allCost allCostAt levelBudget)

namespace AuthzProof.SchemaRules
open Gives DescriptorSize

/-- A name with room for a key of its own in a table. -/
def NameFits (x : Str) : Prop := x.bytes.val.length ≤ 8589934592

theorem NameFits.key {x : Str} (h : NameFits x) : Table.Short x.bytes.val :=
  Nat.lt_of_le_of_lt (show 9 * (x.bytes.val.length + 1) ≤ 9 * 8589934593 from Nat.mul_le_mul_left 9 (Nat.succ_le_succ h)) (by decide)

/-- Every declaration is in one of the first `n` files, and no name is longer than the descriptor allows. -/
structure Placed (n : Nat) (s : Schema) : Prop where
  messages : ∀ m ∈ s.messages.val, m.file.val < n ∧ NameFits m.name
  services : ∀ v ∈ s.services.val, v.file.val < n ∧ NameFits v.name
  extensions : ∀ e ∈ s.extensions.val, e.file.val < n
  enums : ∀ e ∈ s.enums.val, NameFits e.name

/-- A file whose public imports are among its imports, with no more imports, options or names than a descriptor has room for. -/
def Sound (f : descriptor.schema.File) : Prop :=
  (∀ i ∈ f.public_dependencies.val, i.val < f.dependencies.val.length) ∧
  f.dependencies.val.length + f.option_dependencies.val.length ≤ 33554432 ∧ Fit f.options ∧
  f.package.bytes.val.length ≤ 16777216 ∧ NameFits f.name

/-- What a decoded schema refers to is there, and its tables tell where. -/
class Linked (s : Schema) : Prop where
  wide : Wide s 0
  few : s.files.val.length ≤ 16777216
  complete : Complete s.files.val
  sound : ∀ f ∈ s.files.val, Sound f
  placed : Placed s.files.val.length s
  indexed : NameTables.Indexed s
  linking : Linking s.files.val s.links

attribute [instance] Linked.indexed

theorem Linked.message_file {s : Schema} (h : Linked s) (m : descriptor.schema.Message) (mem : m ∈ s.messages.val) :
    m.file.val < s.files.val.length := (h.placed.messages m mem).1

theorem Linked.service_file {s : Schema} (h : Linked s) (v : descriptor.schema.Service) (mem : v ∈ s.services.val) :
    v.file.val < s.files.val.length := (h.placed.services v mem).1

/-- Reading declarations leaves the files alone and places what it adds. -/
def Adding (n : Nat) (s s' : Schema) : Prop := s'.files = s.files ∧ (Placed n s → Placed n s')

theorem Adding.refl {n s} : Adding n s s := ⟨rfl, id⟩
theorem Adding.then {n s t u} (h : Adding n s t) (k : Adding n t u) : Adding n s u := ⟨k.1.trans h.1, fun p => k.2 (h.2 p)⟩

/-- A name inside a parent that is not too long. -/
theorem named_brief {p n full : Str} (hp : p.bytes.val.length ≤ 4294967296) {d : Record} (fit : Fit d) (hn : Local d (.Ok n)) (h : Qualified p n full) :
    NameFits full := by
  have := named_length h
  have : n.bytes.val.length ≤ 16777216 := local_short fit hn
  unfold NameFits; omega

theorem enums_add {p : Str} {b r t s s' n} (hp : p.bytes.val.length ≤ 4294967296) (fit : Fit r) (h : Enums p b r t s (.Ok s')) : Adding n s s' := by
  obtain ⟨ds, hds, h⟩ := Then.ok h
  refine (Goes.keeps (fun xs t => Adding n s t ∧ ∀ d ∈ xs, Fit d) (fun d xs t t' inv h => ⟨inv.1.then ?_, fun d m => inv.2 d (by simp [m])⟩)
    ⟨.refl, kids_fit fit hds⟩ h).1
  obtain ⟨_, hn, _, hf, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, v, hv, e⟩ := Then.ok h
  cases e
  refine ⟨rfl, fun ⟨a, b, c, d'⟩ => ⟨a, b, c, fun e m => ?_⟩⟩
  dsimp only at m; rw [hv] at m; rcases List.mem_append.mp m with m | m
  · exact d' e m
  · simp at m; subst m; exact named_brief hp (inv.2 d (by simp)) hn hf

theorem extensions_add {file : Std.Usize} {parent b p r t s s' n} (lt : file.val < n) (h : Extensions file parent b p r t s (.Ok s')) : Adding n s s' := by
  obtain ⟨ds, _, h⟩ := Then.ok h
  refine Goes.keeps (fun _ t => Adding n s t) (fun d xs t t' inv h => inv.then ?_) .refl h
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, v, hv, e⟩ := Then.ok h
  cases e
  refine ⟨rfl, fun ⟨a, b, c, d'⟩ => ⟨a, b, fun e m => ?_, d'⟩⟩
  dsimp only at m; rw [hv] at m; rcases List.mem_append.mp m with m | m
  · exact c e m
  · simp at m; subst m; exact lt

theorem services_add {file : Std.Usize} {p : Str} {r s s' n} (lt : file.val < n) (hp : p.bytes.val.length ≤ 4294967296) (fit : Fit r)
    (h : Services file p r s (.Ok s')) : Adding n s s' := by
  obtain ⟨ds, hds, h⟩ := Then.ok h
  refine (Goes.keeps (fun xs t => Adding n s t ∧ ∀ d ∈ xs, Fit d) (fun d xs t t' inv h => ⟨inv.1.then ?_, fun d m => inv.2 d (by simp [m])⟩)
    ⟨.refl, kids_fit fit hds⟩ h).1
  obtain ⟨_, hn, _, hf, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, v, hv, e⟩ := Then.ok h
  cases e
  refine ⟨rfl, fun ⟨a, b, c, d'⟩ => ⟨a, fun e m => ?_, c, d'⟩⟩
  dsimp only at m; rw [hv] at m; rcases List.mem_append.mp m with m | m
  · exact b e m
  · simp at m; subst m; exact ⟨lt, named_brief hp (inv.2 d (by simp)) hn hf⟩

theorem level_add {file : Std.Usize} {b p depth ds s s' w n} (lt : file.val < n) (le : depth ≤ 64) (good : ∀ d ∈ ds, Good depth d)
    (h : Level file b p depth s ds (.Ok (s', w))) : Adding n s s' := by
  refine (Goes.keeps (fun xs t => Adding n s t.1 ∧ ∀ d ∈ xs, Good depth d) (fun d xs t t' inv h => ⟨inv.1.then ?_, fun d m => inv.2 d (by simp [m])⟩)
    ⟨.refl, good⟩ h).1
  obtain ⟨fit, par⟩ := inv.2 d (by simp)
  have hp : d.parent.bytes.val.length ≤ 2147483648 := by
    have := Nat.mul_le_mul_right 16777217 le; omega
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
  obtain ⟨x, hn, full, hf, h⟩ := Then.ok h
  have hfull : full.bytes.val.length ≤ 4294967296 := by
    have := named_length hf; have : x.bytes.val.length ≤ 16777216 := local_short fit hn; omega
  obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, h1, h⟩ := Then.ok h
  obtain ⟨_, h2, v, hv, e⟩ := Then.ok h
  cases e
  refine ((enums_add hfull fit h1).then (extensions_add lt h2)).then ⟨rfl, fun ⟨a, b, c, d'⟩ => ⟨fun e m => ?_, b, c, d'⟩⟩
  dsimp only at m; rw [hv] at m; rcases List.mem_append.mp m with m | m
  · exact a e m
  · simp at m; subst m; exact ⟨lt, Nat.le_trans hfull (by decide)⟩

theorem levels_add {file : Std.Usize} {b p n k} (lt : file.val < n) {depth s ds o} (h : Levels file b p depth s ds o) : ∀ s', o = .Ok s' → depth ≤ 64 →
    (depth = 64 → ds = []) → Wide s (levelBudget ds + k) → (∀ d ∈ ds, Good (depth + 1) d) → Adding n s s' := by
  induction h with
  | nil => intro s' e; cases e; exact fun _ _ _ _ => .refl
  | err _ => intro s' e; cases e
  | next h _ ih =>
    intro s' e le empty w good
    have le : _ + 1 ≤ 64 := Nat.lt_of_le_of_ne le fun is => by cases empty is
    obtain ⟨w', good', empty'⟩ := level_keeps w good h
    exact (level_add lt le good h).then (ih s' e le empty' w' good')

theorem types_add {file : Std.Usize} {p : Str} {r b q s s' n k} (lt : file.val < n) (hp : p.bytes.val.length ≤ 16777217) (fit : Fit r)
    (w : Wide s (allCostAt (tag 4) r.fields.val + allCostAt (tag 5) r.fields.val + allCostAt (tag 7) r.fields.val + k))
    (h : Types file p r b q s (.Ok s')) : Adding n s s' := by
  obtain ⟨_, h1, h⟩ := Then.ok h
  obtain ⟨_, h2, h⟩ := Then.ok h
  obtain ⟨ds, h3, h⟩ := Then.ok h
  have w1 := enums_wide (k := allCostAt (tag 7) r.fields.val + (allCostAt (tag 4) r.fields.val + k)) h1 (w.less (by omega))
  obtain ⟨w3, good⟩ := waiting_start (k := k) h3 fit hp (extensions_wide h2 w1)
  exact ((enums_add (by omega) fit h1).then (extensions_add lt h2)).then (levels_add lt h _ rfl (by decide) (by omega) w3 good)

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
      string_fact (((string_gives r _).iff _).mpr m2) fit.small,
      Nat.le_trans (string_fact (((string_gives r _).iff _).mpr m1) fit.small) (by decide)⟩
    cases m10 with
    | ok h => simpa using imported_within h (by simp) _ rfl

/-! ## The set -/

theorem Placed.more {n m : Nat} (le : n ≤ m) {s : Schema} (h : Placed n s) : Placed m s :=
  ⟨fun x h' => (h.messages x h').imp_left (Nat.lt_of_lt_of_le · le), fun x h' => (h.services x h').imp_left (Nat.lt_of_lt_of_le · le),
    fun x h' => Nat.lt_of_lt_of_le (h.extensions x h') le, h.enums⟩

theorem file_links {s s' : Schema} {bytes : Slice Std.U8} {k} (h : FileDecl s bytes (.Ok s')) (sound : ∀ f ∈ s.files.val, Sound f)
    (placed : Placed s.files.val.length s) (w : Wide s (bytes.val.length + 1 + k)) :
    s'.files.val.length = s.files.val.length + 1 ∧ (∀ f ∈ s'.files.val, Sound f) ∧ Placed s'.files.val.length s' := by
  obtain ⟨r, hr, h⟩ := Then.ok h
  have ⟨most, cost⟩ := parse_cost hr
  have fit : Fit r := Nat.le_trans cost most
  have split := parts r.fields.val
  obtain ⟨f, hf, h⟩ := Then.ok h
  have ⟨hp, _⟩ := header_fit fit hf
  have grown : ∀ {v : Vec descriptor.schema.File}, v.val = s.files.val ++ [f] → ∀ g ∈ v.val, Sound g := by
    intro v hv g m
    rw [hv] at m; rcases List.mem_append.mp m with m | m
    · exact sound g m
    · simp at m; subst m; exact header_sound fit hf
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, v, hv, e⟩ := Then.ok h
    cases e
    have len : v.val.length = s.files.val.length + 1 := by rw [hv]; simp
    obtain ⟨a, b, c, d⟩ := placed.more (Nat.le_succ _)
    exact ⟨len, grown hv, by dsimp only; rw [len]; exact ⟨a, b, c, d⟩⟩
  · obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨s1, h1, h⟩ := Then.ok h
    obtain ⟨s2, h2, v, hv, e⟩ := Then.ok h
    cases e
    have lt : (alloc.vec.Vec.len s.files).val < s.files.val.length + 1 := by simp
    obtain ⟨same, place⟩ := (types_add (k := 0) lt hp fit (w.less (by omega)) h1).then (services_add lt (by omega) fit h2)
    rw [same] at hv
    obtain ⟨a, b, c, d⟩ := place (placed.more (Nat.le_succ _))
    have len : v.val.length = s.files.val.length + 1 := by rw [hv]; simp
    refine ⟨len, grown hv, ?_⟩
    dsimp only; rw [len]; exact ⟨a, b, c, d⟩

/-! ## When every file is read -/

/-- What holds of a schema while its files are read. -/
structure Read (s : Schema) : Prop where
  wide : Wide s 0
  few : s.files.val.length ≤ 16777216
  sound : ∀ f ∈ s.files.val, Sound f
  placed : Placed s.files.val.length s

theorem spelled_apart {ns : List Str} (h : ns.Nodup) : (ns.map fun n => n.bytes.val).Nodup :=
  List.Pairwise.map _ (fun _ _ ne same => ne (NameTables.spelled_alike same)) h

theorem distinct_names {α : Type} {name : α → Str} {xs : List α} : (NameTables.spellings name xs).Nodup ↔ (xs.map name).Nodup := by
  have e : NameTables.spellings name xs = (xs.map name).map fun n => n.bytes.val := by simp [NameTables.spellings]
  rw [e]
  exact ⟨ShapeBound.nodup_of_map, spelled_apart⟩

theorem declared_names (s : Schema) : NameTables.declared s = (names s).map fun n => n.bytes.val := by
  simp [NameTables.declared, names, NameTables.spellings, Function.comp_def]

theorem declared_distinct (s : Schema) : (NameTables.declared s).Nodup ↔ (names s).Nodup := by
  rw [declared_names]
  exact ⟨ShapeBound.nodup_of_map, spelled_apart⟩

/-- The end of decoding: it numbers the names and resolves the imports, or refuses what `Settle` refuses. -/
theorem settle_total {s : Schema} (r : Read s) :
    ∃ o, descriptor.schema.Schema.decode_loop.body ⟨[]⟩ s = .ok (.done o) ∧ (∀ b, Settle s b ↔ b = o) ∧ ∀ s', o = .Ok s' → Linked s' := by
  have wide : ∀ {n : Nat}, n ≤ 13194139533312 → n < UScalarTy.Usize.size := fun h => Nat.lt_of_le_of_lt h (by decide)
  obtain ⟨w1, w2, w3, w4, w5⟩ := r.wide
  rcases NameTables.name_files s (wide (by have := r.few; omega)) (fun f m => (r.sound f m).2.2.2.2.key) with ⟨files, runF, numF⟩ | ⟨runF, twice⟩
  · have ndF : (s.files.val.map (·.name)).Nodup := distinct_names.mp numF.distinct
    let t : Schema := { s with file_names := files }
    have declared_t : NameTables.declared t = NameTables.declared s := rfl
    rcases NameTables.name_symbols t (wide (by simp [NameTables.declared, t]; omega)) (fun k m => by
        rw [declared_t, declared_names] at m
        obtain ⟨n, inside, rfl⟩ := List.mem_map.mp m
        simp only [names, List.mem_append, List.mem_map] at inside
        rcases inside with (⟨x, m, e⟩ | ⟨x, m, e⟩) | ⟨x, m, e⟩
        · exact e ▸ (r.placed.messages x m).2.key
        · exact e ▸ (r.placed.services x m).2.key
        · exact e ▸ (r.placed.enums x m).key) with ⟨symbols, runS, numS⟩ | ⟨runS, twice⟩
    · have ndS : (names s).Nodup := (declared_distinct s).mp numS.distinct
      rcases resolve_exact (files := alloc.vec.Vec.deref s.files) numF ndF r.few (fun f m => by
          have := (r.sound f m).2.1; simp only [imported, List.length_append]; omega) with ⟨whole, links, runL, linking⟩ | ⟨part, runL⟩
      · have whole : Complete s.files.val := whole
        refine ⟨.Ok { s with file_names := files, symbols, links }, ?_, fun b => ?_, fun s' e => ?_⟩
        · exact on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, runF, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, runS, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, runL, rfl⟩⟩⟩⟩⟩⟩
        · rw [Settle, pick_false (Classical.not_not.mpr ndF), pick_false (Classical.not_not.mpr ndS), pick_true whole]
          constructor
          · rintro ⟨a, b', c, e1, e2, e3, e4⟩
            cases runF.symm.trans e1; cases runS.symm.trans e2; cases runL.symm.trans e3; exact e4
          · rintro rfl; exact ⟨files, symbols, links, runF, runS, runL, rfl⟩
        · cases e
          exact ⟨⟨w1, w2, w3, w4, w5⟩, r.few, whole, r.sound, ⟨r.placed.messages, r.placed.services, r.placed.extensions, r.placed.enums⟩, ⟨numF, numS⟩, linking⟩
      · have part : ¬ Complete s.files.val := part
        refine ⟨.Err .InvalidImport, ?_, fun b => ?_, fun _ e => by cases e⟩
        · exact on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, runF, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, runS, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, runL, rfl⟩⟩⟩⟩⟩⟩
        · rw [Settle, pick_false (Classical.not_not.mpr ndF), pick_false (Classical.not_not.mpr ndS), pick_false part]; exact Iff.rfl
    · refine ⟨.Err .DuplicateSymbol, ?_, fun b => ?_, fun _ e => by cases e⟩
      · exact on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, runF, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, runS, rfl⟩⟩⟩⟩
      · rw [Settle, pick_false (Classical.not_not.mpr ndF), pick_true (mt (declared_distinct s).mpr twice)]; exact Iff.rfl
  · refine ⟨.Err .InvalidImport, ?_, fun b => ?_, fun _ e => by cases e⟩
    · exact on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, runF, rfl⟩⟩
    · rw [Settle, pick_true (mt distinct_names.mpr twice)]; exact Iff.rfl

/-! ## The set -/

/-- Settling fills in the tables and changes nothing that was declared. -/
theorem settle_ok {s t : Schema} (h : Settle s (.Ok t)) : ∃ files symbols links, t = { s with file_names := files, symbols, links } := by
  rcases h with ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩
  · cases h
  · cases h
  · obtain ⟨a, b, c, _, _, _, e⟩ := h; cases e; exact ⟨a, b, c, rfl⟩
  · cases h

/-- What holds with these fields of the set left to read. -/
structure Reading (fs : List wire.Field) (s : Schema) : Prop where
  wide : Wide s (allCost fs)
  few : s.files.val.length + allCost fs ≤ 16777216
  sound : ∀ f ∈ s.files.val, Sound f
  placed : Placed s.files.val.length s

theorem Reading.keep {f : wire.Field} {fs s s'} (r : Reading (f :: fs) s) (h : SetField s f (.Ok s')) : Reading fs s' := by
  obtain ⟨w, few, sound, placed⟩ := r
  rw [SchemaTotalBound.allCost_cons] at w few
  obtain ⟨number, value⟩ := f
  cases value with
  | Bytes data =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · have w' : Wide s (data.val.length + 1 + allCost fs) := w.less (by simp [SchemaTotalBound.fieldCost]; omega)
      obtain ⟨one, sound, placed⟩ := file_links h sound placed w'
      exact ⟨file_wide h w', by simp [SchemaTotalBound.fieldCost] at few; omega, sound, placed⟩
    · cases h; exact ⟨w.less (by omega), by omega, sound, placed⟩
  | _ => cases h; exact ⟨w.less (by omega), by omega, sound, placed⟩

theorem Reading.read {s} (r : Reading [] s) : Read s := ⟨r.wide, by have := r.few; omega, r.sound, r.placed⟩

theorem reading_start {tags} {fs : List wire.Field} (most : allCost fs ≤ 16777216) : Reading fs (blank tags) := by
  refine ⟨?_, by simp [blank]; omega, by simp [blank], ⟨by simp [blank], by simp [blank], by simp [blank], by simp [blank]⟩⟩
  constructor <;> simp [blank] <;> omega

theorem blank_starts (tags : descriptor.extensions.AuthzExtensions) : descriptor.schema.Schema.empty tags = .ok (blank tags) := rfl

/-- Whatever bytes are given, decoding returns the schema they declare, or the first thing wrong with them. -/
theorem decode_gives (bytes : Slice Std.U8) (tags : descriptor.extensions.AuthzExtensions) : Gives Eq (descriptor.schema.Schema.decode bytes tags) (Declares bytes tags) := by
  refine tries (parse_gives bytes) (fun set hset => ?_) (by passes)
  have ⟨most, cost⟩ := parse_cost hset
  refine known (blank_starts tags) (known rfl ?_)
  refine each (body := fun x => descriptor.schema.Schema.decode_loop.body x.1 x.2) Reading (fun s r => ?_)
    (fun f fs s r => ⟨?_, fun s' h => r.keep h⟩) set.fields.val (blank tags) (reading_start (Nat.le_trans cost most))
  · obtain ⟨o, run, rule, _⟩ := settle_total r.read
    exact ⟨_, o, run, .done rfl, rule⟩
  · have w := r.wide
    rw [SchemaTotalBound.allCost_cons] at w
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

theorem decode_exact (bytes : Slice Std.U8) (tags : descriptor.extensions.AuthzExtensions) (out : Ans Schema) :
    descriptor.schema.Schema.decode bytes tags = .ok out ↔ Declares bytes tags out :=
  (decode_gives bytes tags).iff out

/-- What any descriptor bytes declare is complete. -/
theorem declared_linked {bytes : Slice Std.U8} {tags s} (h : Declares bytes tags (.Ok s)) : Linked s := by
  obtain ⟨set, hset, h⟩ := Then.ok h
  have ⟨most, cost⟩ := parse_cost hset
  have all : ∀ {fs : List wire.Field} {t : Schema}, Goes SetField Settle t fs (.Ok s) → Reading fs t → Linked s := by
    intro fs
    induction fs with
    | nil =>
      intro t h r
      obtain ⟨o, _, rule, links⟩ := settle_total r.read
      cases h with | nil h => exact links s ((rule _).mp h).symm
    | cons f fs ih => intro t h r; cases h with | on h rest => exact ih rest (r.keep h)
  exact all h (reading_start (Nat.le_trans cost most))

#print axioms decode_exact
#print axioms declared_linked
end AuthzProof.SchemaRules
