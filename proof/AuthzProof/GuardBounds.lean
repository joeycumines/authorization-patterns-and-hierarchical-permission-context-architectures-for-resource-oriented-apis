module
public import AuthzProof.SchemaLinks

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

private def SafeFields (v : Vec descriptor.schema.Column) : Prop :=
  v.val.length ≤ 4096 ∧ ∀ c ∈ v.val, Fit c.options ∧ Short c.name ∧ Short c.json_name

private def SafeMessages (s : Schema) : Prop :=
  ∀ m ∈ s.messages.val, SafeFields m.fields

private theorem json_shorter {upper : Bool} {xs out : List Std.U8} (h : SchemaDecodeExact.JsonBytes upper xs out) : out.length ≤ xs.length := by
  induction h with
  | nil => simp
  | underscore | upper | plain => simp; omega

private theorem field_fit {b g p e r c} (fit : Fit r) (h : FieldDecl b g p e r (.Ok c)) :
    Fit c.options ∧ Short c.name ∧ Short c.json_name := by
  obtain ⟨_, localName, h⟩ := Then.ok h
  rcases h with ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
  · cases h
  · cases h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, merged, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  rcases h with ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
  · cases h
  · cases h
  obtain ⟨_, title, h⟩ := Then.ok h
  cases h
  refine ⟨merged_fit fit merged,local_short fit localName,?_⟩
  rcases title with ⟨_, given⟩ | ⟨_, _, made, eq⟩
  · exact string_fact ((Record.string_exact ..).mpr given) fit.small
  · cases eq; exact Nat.le_trans (json_shorter made) (local_short fit localName)

private theorem fields_safe {b p r fs} (fit : Fit r) (h : Fields b p r (.Ok fs)) : SafeFields fs := by
  rcases h with ⟨_, h⟩ | ⟨cap, h⟩
  · cases h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨ds, children, h⟩ := Then.ok h
  have few : ds.val.length ≤ 4096 := by
    obtain ⟨l, read, eq⟩ := children
    rw [eq, read.length_eq]
    exact Nat.le_of_not_gt cap
  have inv := Goes.keeps (fun xs v => v.val.length + xs.length ≤ 4096 ∧
      (∀ c ∈ v.val, Fit c.options ∧ Short c.name ∧ Short c.json_name) ∧ ∀ d ∈ xs, Fit d)
    (fun d xs v v' inv step => ?_) ⟨by simpa using few, by simp, kids_fit fit children⟩ h
  · exact ⟨inv.1, inv.2.1⟩
  obtain ⟨_, decl, step⟩ := Then.ok step
  obtain ⟨_, _, step⟩ := Then.ok step
  rcases step with ⟨_, bad⟩ | ⟨_, w, hw, eq⟩
  · cases bad
  cases eq
  rw [hw]
  refine ⟨by have := inv.1; simp at this ⊢; omega, ?_, fun y hy => inv.2.2 y (by simp [hy])⟩
  intro c hc
  rcases List.mem_append.mp hc with old | last
  · exact inv.2.1 c old
  cases List.mem_singleton.mp last
  exact field_fit (inv.2.2 d (by simp)) decl

private theorem nested_fit {v : Vec Declaration} {p f r n w}
    (h : Nested v p f r n (.Ok w)) (fit : Fit r)
    (hv : ∀ d ∈ v.val, Fit d.record) : ∀ d ∈ w.val, Fit d.record := by
  obtain ⟨ds, kids, _, hw, eq⟩ := Then.ok h
  cases eq
  intro d mem
  rw [hw, List.mem_append, List.mem_map] at mem
  rcases mem with old | ⟨x, hx, rfl⟩
  · exact hv d old
  · exact kids_fit fit kids x hx

private theorem enums_safe {p b r t s s'} (h : Enums p b r t s (.Ok s')) (safe : SafeMessages s) : SafeMessages s' := by
  obtain ⟨_, _, h⟩ := Then.ok h
  refine Goes.keeps (fun _ => SafeMessages) (fun _ _ _ _ inv h => ?_) safe h
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, _, _, eq⟩ := Then.ok h
  cases eq; exact inv

private theorem extensions_safe {file parent b p r t s s'} (h : Extensions file parent b p r t s (.Ok s')) (safe : SafeMessages s) : SafeMessages s' := by
  obtain ⟨_, _, h⟩ := Then.ok h
  refine Goes.keeps (fun _ => SafeMessages) (fun _ _ _ _ inv h => ?_) safe h
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, _, _, eq⟩ := Then.ok h
  cases eq; exact inv

private theorem services_safe {file p r s s'} (h : Services file p r s (.Ok s')) (safe : SafeMessages s) : SafeMessages s' := by
  obtain ⟨_, _, h⟩ := Then.ok h
  refine Goes.keeps (fun _ => SafeMessages) (fun _ _ _ _ inv h => ?_) safe h
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, _, _, eq⟩ := Then.ok h
  cases eq; exact inv

private theorem level_safe {file b p depth s ds s' w}
    (h : Level file b p depth s ds (.Ok (s', w))) (safe : SafeMessages s)
    (fit : ∀ d ∈ ds, Fit d.record) : SafeMessages s' ∧ ∀ d ∈ w.val, Fit d.record := by
  have done := Goes.keeps (fun xs t => SafeMessages t.1 ∧ (∀ d ∈ t.2.val, Fit d.record) ∧
      ∀ d ∈ xs, Fit d.record)
    (fun d xs t t' inv step => ?_) ⟨safe, by simp, fit⟩ h
  · exact ⟨done.1, done.2.1⟩
  have fd := inv.2.2 d (by simp)
  rcases step with ⟨_, bad⟩ | ⟨_, step⟩
  · cases bad
  obtain ⟨_, _, _, _, step⟩ := Then.ok step
  obtain ⟨_, _, step⟩ := Then.ok step
  obtain ⟨_, _, step⟩ := Then.ok step
  obtain ⟨_, _, step⟩ := Then.ok step
  obtain ⟨_, fields, step⟩ := Then.ok step
  obtain ⟨_, nested, step⟩ := Then.ok step
  obtain ⟨_, enums, step⟩ := Then.ok step
  obtain ⟨_, extensions, _, hw, eq⟩ := Then.ok step
  cases eq
  refine ⟨?_, nested_fit nested fd inv.2.1, fun y hy => inv.2.2 y (by simp [hy])⟩
  intro m mem
  dsimp only at mem
  rw [hw] at mem
  rcases List.mem_append.mp mem with old | last
  · exact extensions_safe extensions (enums_safe enums inv.1) m old
  cases List.mem_singleton.mp last
  exact fields_safe fd fields

private theorem levels_safe {file b p depth s ds o} (h : Levels file b p depth s ds o)
    (safe : SafeMessages s) (fit : ∀ d ∈ ds, Fit d.record) :
    ∀ s', o = .Ok s' → SafeMessages s' := by
  induction h with
  | nil => intro _ eq; cases eq; exact safe
  | err => intro _ eq; cases eq
  | next h _ ih =>
    obtain ⟨safe', fit'⟩ := level_safe h safe fit
    exact ih safe' fit'

private theorem file_safe {s bytes s'} (h : FileDecl s bytes (.Ok s'))
    (safe : SafeMessages s) : SafeMessages s' := by
  obtain ⟨r, read, h⟩ := Then.ok h
  have ⟨most, cost⟩ := parse_cost read
  have fit : Fit r := Nat.le_trans cost most
  obtain ⟨_, _, h⟩ := Then.ok h
  rcases h with ⟨_, bad⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
  · cases bad
  · obtain ⟨_, _, _, _, eq⟩ := Then.ok h
    cases eq; exact safe
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, types, h⟩ := Then.ok h
  obtain ⟨_, services, _, _, eq⟩ := Then.ok h
  cases eq
  obtain ⟨_, enums, types⟩ := Then.ok types
  obtain ⟨_, extensions, types⟩ := Then.ok types
  obtain ⟨_, nested, levels⟩ := Then.ok types
  have result := services_safe services (levels_safe levels (extensions_safe extensions (enums_safe enums safe))
    (nested_fit nested fit (by simp)) _ rfl)
  exact result

private theorem set_safe {fs : List wire.Field} {s s' : Schema}
    (h : Goes SetField (fun s => Pick (Complete s.files.val) (Ok s) (Refuse .InvalidImport)) s fs (.Ok s'))
    (safe : SafeMessages s) : SafeMessages s' := by
  induction fs generalizing s with
  | nil =>
    cases h with
    | nil h =>
      rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · cases h; exact safe
      · cases h
  | cons f fs ih =>
    cases h with
    | on step rest =>
      apply ih rest
      obtain ⟨number, value⟩ := f
      cases value with
      | Bytes data =>
        rcases step with ⟨_, h⟩ | ⟨_, h⟩
        · exact file_safe h safe
        · cases h; exact safe
      | _ => cases step; exact safe

/-- The decoder caps each message separately. Merged field options also
fit the original descriptor budget, including inside nested messages. -/
theorem declared_guard_bounds {bytes : Slice Std.U8} {tags s} (h : Declares bytes tags (.Ok s)) :
    (∀ m ∈ s.messages.val, m.fields.val.length ≤ 4096) ∧
    (∀ m ∈ s.messages.val, ∀ c ∈ m.fields.val, Fit c.options) := by
  obtain ⟨_, _, h⟩ := Then.ok h
  have safe := set_safe h (by simp [SafeMessages])
  exact ⟨fun m hm => (safe m hm).1, fun m hm c hc => ((safe m hm).2 c hc).1⟩

theorem declared_column_names {bytes : Slice Std.U8} {tags s} (h : Declares bytes tags (.Ok s)) :
    ∀ m ∈ s.messages.val, ∀ c ∈ m.fields.val, Short c.name := by
  obtain ⟨_, _, h⟩ := Then.ok h
  have safe := set_safe h (by simp [SafeMessages])
  exact fun m hm c hc => ((safe m hm).2 c hc).2.1

/-- A JSON name, given or made from the field's name, fits the descriptor too. -/
theorem declared_json_names {bytes : Slice Std.U8} {tags s} (h : Declares bytes tags (.Ok s)) :
    ∀ m ∈ s.messages.val, ∀ c ∈ m.fields.val, Short c.json_name := by
  obtain ⟨_, _, h⟩ := Then.ok h
  have safe := set_safe h (by simp [SafeMessages])
  exact fun m hm c hc => ((safe m hm).2 c hc).2.2

end AuthzProof.SchemaRules
#print axioms AuthzProof.SchemaRules.declared_guard_bounds
