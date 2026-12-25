module
public import AuthzProof.CatalogFacts
public import AuthzProof.BindingReads
public import AuthzProof.BinderChecks
public import AuthzProof.Text

/-! UTF-8 validity of every request path, condition, batch field, writer body
    and permission key in an accepted catalog, together with `BindingReads.Named` for every
    attached writer shape. -/

@[expose] public section
open Aeneas.Bounded authz

namespace AuthzProof.Binder
open SchemaRules Gives

/-- A key is text with something in it. -/
def Spoken (k : Str) : Prop := k.bytes.val ≠ [] ∧ Utf8Valid k.bytes.val

structure MethodPaths (d : descriptor.Method) : Prop where
  requirements : ∀ r ∈ d.requirements.val,
    (∀ p, PathOf r.binding p → Utf8Valid p.bytes.val) ∧
    (∀ cond, r.condition = some cond → Utf8Valid cond.bytes.val)
  address : ∀ a, d.address = some a → ∀ p, PathOf a.binding p → Utf8Valid p.bytes.val
  batch : ∀ cfg, d.batch = some cfg →
    Utf8Valid cfg.items.bytes.val ∧
    (∀ b p, cfg.parent = some b → PathOf b p → Utf8Valid p.bytes.val) ∧
    (∀ id, cfg.item_id = some id → Utf8Valid id.bytes.val)
  writer : ∀ w, d.writer = some w →
    Utf8Valid w.body.bytes.val ∧
    (∀ p, PathOf w.binding p → Utf8Valid p.bytes.val)
  keys : ∀ p ∈ ChecksOf d, Spoken p.key

def MethodNamed (d : descriptor.Method) : Prop :=
  ∀ w, d.writer = some w → BindingReads.Named w

/-! ## Small UTF-8 and method helpers -/

private theorem utf8_qualified {a b out : Str}
    (ha : Utf8Valid a.bytes.val) (hb : Utf8Valid b.bytes.val)
    (hq : SchemaDecodeExact.Qualified a b out) : Utf8Valid out.bytes.val := by
  rcases hq with ⟨_, rfl⟩ | ⟨_, eq⟩
  · exact hb
  · rw [eq]
    have dot : Utf8Valid ((⟨46, by decide⟩ : Std.U8) :: b.bytes.val) :=
      .cons (unit := [⟨46, by decide⟩]) (.ascii (by decide)) hb
    exact Text.concatenate ha dot

private theorem spoken_qualified {a b out : Str} (ha : Utf8Valid a.bytes.val) (hb : Spoken b)
    (hq : SchemaDecodeExact.Qualified a b out) : Spoken out := by
  refine ⟨?_, utf8_qualified ha hb.2 hq⟩
  rcases hq with ⟨_, rfl⟩ | ⟨_, eq⟩
  · exact hb.1
  · rw [eq]; simp

private theorem camel_spoken {t : Str} (camel : Authoring.LowerCamel t) (text : Utf8Valid t.bytes.val) : Spoken t := by
  refine ⟨fun none => ?_, text⟩
  unfold Authoring.LowerCamel at camel
  rw [none] at camel; exact camel

private theorem standard_spoken {r : Resource} {op p} (plural : Utf8Valid r.plural.bytes.val) (h : StandardKey r op p) : Spoken p.key := by
  obtain ⟨key, spelled, rfl⟩ := h
  exact spoken_qualified plural (by cases op <;> exact ⟨by decide, .of_ascii (by decide)⟩) spelled

private theorem utf8_item_path {nested out : Str}
    (hn : Utf8Valid nested.bytes.val) (hi : ItemPath nested out) : Utf8Valid out.bytes.val := by
  rw [hi]
  exact Text.concatenate (Utf8Valid.of_ascii (by decide)) hn

private theorem utf8_container_at {bs : List Std.U8} {start : Nat} {c : Str}
    (hv : Utf8Valid bs) (hc : ContainerAt bs start (some c)) : Utf8Valid c.bytes.val := by
  obtain ⟨j, _, hbr, _, eq⟩ := hc
  have hj : j < bs.length := (List.getElem?_eq_some_iff.mp hbr.1).1
  have bd : Utf8Boundary bs j :=
    (hv.boundary_iff j).mpr ⟨Nat.le_of_lt hj, by
      rw [List.drop_eq_getElem_cons hj, (List.getElem?_eq_some_iff.mp hbr.1).2]
      rfl⟩
  exact eq ▸ bd.2.1

private theorem pathOf_setVars {a : descriptor.Address} {vars : Vec Str} {p : Str} :
    PathOf (SetVars a vars).binding p ↔ PathOf a.binding p := by
  simp [PathOf, SetVars]

private theorem pathOf_withVariables {a : descriptor.Address} {vars : Vec Str} {p : Str} :
    PathOf (WithVariables a vars).binding p ↔ PathOf a.binding p := by
  unfold WithVariables
  cases a.binding.per_item <;> simp [PathOf]

private theorem methodPaths_with_batch {d : descriptor.Method} {batch : Option descriptor.Batch}
    (base : MethodPaths d)
    (hb : ∀ cfg, batch = some cfg →
      Utf8Valid cfg.items.bytes.val ∧
      (∀ b p, cfg.parent = some b → PathOf b p → Utf8Valid p.bytes.val) ∧
      (∀ id, cfg.item_id = some id → Utf8Valid id.bytes.val)) :
    MethodPaths { d with batch } where
  requirements := base.requirements
  address := base.address
  batch := hb
  writer := base.writer
  keys := base.keys

private theorem methodPaths_residual {path rpc disp eff} {m : descriptor.Method}
    (h : Residual path rpc disp eff (.Ok m)) : MethodPaths m ∧ MethodNamed m := by
  cases h
  exact ⟨⟨by simp, by simp, by simp, by simp, by simp [ChecksOf, GuardPermissions]⟩, by simp [MethodNamed]⟩

private theorem methodPaths_unknown (rpc : descriptor.schema.Rpc) (path : Str) :
    MethodPaths (UnknownMethod rpc path) ∧ MethodNamed (UnknownMethod rpc path) :=
  ⟨⟨by simp [UnknownMethod], by simp [UnknownMethod], by simp [UnknownMethod],
    by simp [UnknownMethod], by simp [ChecksOf, GuardPermissions, UnknownMethod]⟩, by simp [MethodNamed, UnknownMethod]⟩

/-! ## Column names from `Declares` are valid UTF-8 -/

private def ValidColumnNames (s : Schema) : Prop :=
  ∀ m ∈ s.messages.val, ∀ c ∈ m.fields.val, Utf8Valid c.name.bytes.val

private theorem local_valid {r name} (h : SchemaRules.Local r (.Ok name)) :
    Utf8Valid name.bytes.val := by
  unfold SchemaRules.Local Symbol.LocalMeaning at h
  cases h with
  | @checked original normalized _ read spell check =>
    cases check
    exact (NameParse.str_ext spell) ▸ Record.StringMeaning.valid read

private theorem field_name_valid {b g p e r c} (h : FieldDecl b g p e r (.Ok c)) :
    Utf8Valid c.name.bytes.val := by
  obtain ⟨_, localName, h⟩ := Then.ok h
  rcases h with ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
  · cases h
  · cases h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  rcases h with ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
  · cases h
  · cases h
  obtain ⟨_, _, h⟩ := Then.ok h
  cases h
  exact local_valid localName

private theorem fields_names_valid {b p r fs} (h : Fields b p r (.Ok fs)) :
    ∀ c ∈ fs.val, Utf8Valid c.name.bytes.val := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  refine Goes.keeps (fun _ v => ∀ c ∈ v.val, Utf8Valid c.name.bytes.val)
    (fun _ _ v v' inv step => ?_) (by simp) h
  obtain ⟨_, decl, step⟩ := Then.ok step
  obtain ⟨_, _, step⟩ := Then.ok step
  rcases step with ⟨_, bad⟩ | ⟨_, w, hw, eq⟩
  · cases bad
  cases eq
  rw [hw]
  intro c hc
  rcases List.mem_append.mp hc with old | last
  · exact inv c old
  · cases List.mem_singleton.mp last
    exact field_name_valid decl

private theorem enums_names {p b r t s s'} (h : Enums p b r t s (.Ok s'))
    (safe : ValidColumnNames s) : ValidColumnNames s' := by
  obtain ⟨_, _, h⟩ := Then.ok h
  refine Goes.keeps (fun _ => ValidColumnNames) (fun _ _ _ _ inv h => ?_) safe h
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, _, _, eq⟩ := Then.ok h
  cases eq
  exact inv

private theorem extensions_names {file parent b p r t s s'}
    (h : Extensions file parent b p r t s (.Ok s'))
    (safe : ValidColumnNames s) : ValidColumnNames s' := by
  obtain ⟨_, _, h⟩ := Then.ok h
  refine Goes.keeps (fun _ => ValidColumnNames) (fun _ _ _ _ inv h => ?_) safe h
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, _, _, eq⟩ := Then.ok h
  cases eq
  exact inv

private theorem services_names {file p r s s'} (h : Services file p r s (.Ok s'))
    (safe : ValidColumnNames s) : ValidColumnNames s' := by
  obtain ⟨_, _, h⟩ := Then.ok h
  refine Goes.keeps (fun _ => ValidColumnNames) (fun _ _ _ _ inv h => ?_) safe h
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, _, _, eq⟩ := Then.ok h
  cases eq
  exact inv

private theorem level_names {file b p depth s ds s' w}
    (h : Level file b p depth s ds (.Ok (s', w))) (safe : ValidColumnNames s) :
    ValidColumnNames s' := by
  refine Goes.keeps (fun _ t => ValidColumnNames t.1) (fun d _ t t' inv step => ?_) safe h
  rcases step with ⟨_, bad⟩ | ⟨_, step⟩
  · cases bad
  obtain ⟨_, _, _, _, step⟩ := Then.ok step
  obtain ⟨_, _, step⟩ := Then.ok step
  obtain ⟨_, _, step⟩ := Then.ok step
  obtain ⟨_, fields, step⟩ := Then.ok step
  obtain ⟨_, _, step⟩ := Then.ok step
  obtain ⟨_, enums, step⟩ := Then.ok step
  obtain ⟨_, extensions, _, hw, eq⟩ := Then.ok step
  cases eq
  intro m mem
  dsimp only at mem
  rw [hw] at mem
  rcases List.mem_append.mp mem with old | last
  · exact extensions_names extensions (enums_names enums inv) m old
  · cases List.mem_singleton.mp last
    exact fields_names_valid fields

private theorem levels_names {file b p depth s ds o} (h : Levels file b p depth s ds o)
    (safe : ValidColumnNames s) : ∀ s', o = .Ok s' → ValidColumnNames s' := by
  induction h with
  | nil => intro _ eq; cases eq; exact safe
  | err => intro _ eq; cases eq
  | next h _ ih => exact ih (level_names h safe)

private theorem file_names {s bytes s'} (h : FileDecl s bytes (.Ok s'))
    (safe : ValidColumnNames s) : ValidColumnNames s' := by
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, _, _, eq⟩ := Then.ok h
    cases eq
    exact safe
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, types, h⟩ := Then.ok h
  obtain ⟨_, services, _, _, eq⟩ := Then.ok h
  cases eq
  obtain ⟨_, enums, types⟩ := Then.ok types
  obtain ⟨_, extensions, types⟩ := Then.ok types
  obtain ⟨_, _, levels⟩ := Then.ok types
  intro m hm
  exact services_names services
    (levels_names levels (extensions_names extensions (enums_names enums safe)) _ rfl) m hm

private theorem set_names {fs : List wire.Field} {s s' : Schema}
    (h : Goes SetField Settle s fs (.Ok s'))
    (safe : ValidColumnNames s) : ValidColumnNames s' := by
  induction fs generalizing s with
  | nil =>
    cases h with
    | nil h =>
      obtain ⟨_, _, _, rfl⟩ := settle_ok h
      exact safe
  | cons f fs ih =>
    cases h with
    | on step rest =>
      apply ih rest
      obtain ⟨_, value⟩ := f
      cases value with
      | Bytes data =>
        rcases step with ⟨_, h⟩ | ⟨_, h⟩
        · exact file_names h safe
        · cases h; exact safe
      | _ => cases step; exact safe

private theorem declared_column_utf8 {bytes : Slice Std.U8} {tags s}
    (h : Declares bytes tags (.Ok s)) : ValidColumnNames s := by
  obtain ⟨_, _, h⟩ := Then.ok h
  exact set_names h (by simp [ValidColumnNames, blank])

/-! ## Resource `name_field`s and plurals are valid UTF-8 -/

private def ValidResourceNames (rs : Vec Resource) : Prop :=
  ∀ r ∈ rs.val, Utf8Valid r.name_field.bytes.val ∧ Utf8Valid r.plural.bytes.val

private theorem resource_name_valid {m v required r} (h : ResourceDecl m v required (.Ok r)) :
    Utf8Valid r.name_field.bytes.val ∧ Utf8Valid r.plural.bytes.val := by
  obtain ⟨_, _, parts, _, h⟩ := Then.ok h
  match parts with
  | [] | [_] | _ :: _ :: _ :: _ => cases h
  | [_, _] =>
    rcases h with ⟨_, h⟩ | ⟨_, bad⟩
    · obtain ⟨_, plural, h⟩ := Then.ok h
      rcases h with ⟨_, h⟩ | ⟨_, bad⟩
      · obtain ⟨field, read, h⟩ := Then.ok h
        rcases h with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, h⟩⟩
        · cases bad
        · cases bad
        obtain ⟨_, _, h⟩ := Then.ok h
        obtain ⟨_, done⟩ := Goes.finish h
        cases done
        refine ⟨?_, Record.StringMeaning.valid plural⟩
        dsimp only
        split
        · exact Utf8Valid.of_ascii (by decide)
        · exact Record.StringMeaning.valid read
      · cases bad
    · cases bad

private theorem added_resource {P : Resource → Prop} {v r w} (prior : ∀ r ∈ v.val, P r) (hr : P r) (step : Adds v r Ok (.Ok w)) :
    ∀ r ∈ w.val, P r := by
  obtain ⟨_, append, same⟩ := step
  cases same
  intro x mem
  rw [append] at mem
  rcases List.mem_append.mp mem with old | last
  · exact prior x old
  · cases List.mem_singleton.mp last
    exact hr

/-- What every resource declaration guarantees, the resources of a package have. -/
theorem local_resources_all {P : Resource → Prop} (declared : ∀ {m v required r}, ResourceDecl m v required (.Ok r) → P r)
    {s pkg rs} (h : LocalResources s pkg (.Ok rs)) : ∀ r ∈ rs.val, P r := by
  refine Goes.keeps (fun _ (v : Vec Resource) => ∀ r ∈ v.val, P r) (fun _ _ v w inv turn => ?_) (by simp) h
  obtain ⟨_, _, turn⟩ := turn
  rcases turn with ⟨_, turn⟩ | ⟨_, eq⟩
  · obtain ⟨a, _, turn⟩ := Then.ok turn
    cases a with
    | none => cases turn; exact inv
    | some _ =>
      rcases turn with ⟨_, bad⟩ | ⟨_, turn⟩
      · cases bad
      obtain ⟨_, decl, turn⟩ := Then.ok turn
      obtain ⟨_, _, turn⟩ := Then.ok turn
      obtain ⟨_, _, turn⟩ := Then.ok turn
      exact added_resource inv (declared decl) turn
  · cases eq; exact inv

/-- And so have the resources of an API, gathered from its packages. -/
theorem combined_resources_all {P : Resource → Prop} (declared : ∀ {m v required r}, ResourceDecl m v required (.Ok r) → P r)
    {p ms own} (sources : RosterSources p ms) (combined : Combined ms (.Ok own)) : ∀ r ∈ own.val, P r := by
  have inv := Goes.through combined (fun st => ∀ r ∈ st.1.val, P r) (by simp) (fun m hm _ _ prior step => ?_)
  · obtain ⟨_, good, same⟩ := inv
    cases same
    exact good
  rcases step with ⟨_, same⟩ | ⟨_, _, _, h⟩
  · cases same; exact prior
  obtain ⟨_, insert, same⟩ := Then.ok h
  cases same
  have valid : ∀ r ∈ m.2.2.2.val, P r := by
    rcases sources.2 m hm with empty | decl
    · simp [empty]
    · exact local_resources_all declared decl
  have keep := Goes.through insert (fun v => ∀ r ∈ v.val, P r) prior (fun x mem _ _ good turn => ?_)
  · obtain ⟨_, good, eq⟩ := keep
    cases eq
    exact good
  obtain ⟨_, _, add⟩ := Then.ok turn
  exact added_resource good (valid _ mem) add

private theorem local_resource_names {s pkg rs} (h : LocalResources s pkg (.Ok rs)) : ValidResourceNames rs :=
  local_resources_all resource_name_valid h

private theorem combined_resource_names {p ms own} (sources : RosterSources p ms)
    (combined : Combined ms (.Ok own)) : ValidResourceNames own :=
  combined_resources_all resource_name_valid sources combined

private theorem offer_resource_names {message v r w} (prior : ValidResourceNames v)
    (offer : Offer message v r (.Ok w)) : ValidResourceNames w := by
  obtain ⟨answer, read, offer⟩ := offer
  cases answer with
  | Err _ => cases offer; exact prior
  | Ok resource =>
    rcases offer with ⟨_, same⟩ | ⟨_, added⟩
    · cases same; exact prior
    · exact added_resource prior (resource_name_valid read) added

private theorem available_resource_names {s own available} (ownOk : ValidResourceNames own)
    (read : AvailableResources s own (.Ok available)) : ValidResourceNames available := by
  obtain ⟨_, messages, files⟩ := Then.ok read
  have initial := Goes.through messages ValidResourceNames ownOk (fun _ _ _ _ prior step => ?_)
  · obtain ⟨_, ok, same⟩ := initial
    cases same
    have final := Goes.through files ValidResourceNames ok (fun _ _ _ _ prior step => ?_)
    · obtain ⟨_, done, last⟩ := final
      cases last
      exact done
    obtain ⟨_, _, offers⟩ := Then.ok step
    obtain ⟨_, done, last⟩ := Goes.through offers ValidResourceNames prior
      (fun _ _ _ _ prev one => offer_resource_names prev one)
    cases last
    exact done
  obtain ⟨_, _, step⟩ := step
  obtain ⟨option, _, step⟩ := Then.ok step
  cases option with
  | none => cases step; exact prior
  | some _ => exact offer_resource_names prior step

/-! ## Writer shape field names are bounded (`BindingReads.Named`), and its guards are spoken -/

private def Written (x : descriptor.WriteField) : Prop :=
  x.name.bytes.val.length ≤ 67108864 ∧ ∀ g, x.guard = some g → Spoken g.key

private theorem finish_field_name {v c output guard child w field}
    (h : FinishField v c output guard child (.Ok (w, field))) : field.name = c.name ∧ field.guard = guard := by
  cases child with
  | none => cases h; exact ⟨rfl, rfl⟩
  | some _ =>
    rcases h with ⟨_, eq⟩ | ⟨_, _, _, _, eq⟩ <;> cases eq <;> exact ⟨rfl, rfl⟩

private theorem member_child_name {s v c output guard w field}
    (h : MemberChild s v c output guard (.Ok (w, field))) : field.name = c.name ∧ field.guard = guard := by
  obtain ⟨_, _, finish⟩ := Then.ok h
  exact finish_field_name finish

private theorem authz_spoken {s f c a} (h : FieldAuthzDecl s f c (.Ok (some a))) : Spoken a.operation := by
  unfold FieldAuthzDecl at h
  split at h
  · cases h
  cases number : s.tags.field <;> rw [number] at h
  · rcases h with ⟨_, bad⟩ | ⟨_, bad⟩ <;> cases bad
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_ | record, _, h⟩ := Then.ok h
  · cases h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  have read {k : Str → Option descriptor.field_guards.FieldAuthz} (own : ∀ op a, k op = some a → a.operation = op)
      (h : Then (Record.StringMeaning record (tag 2)) (fun op => Pick (Authoring.LowerCamel op) (Ok (k op)) (Refuse .InvalidField)) (.Ok (some a))) :
      Spoken a.operation := by
    obtain ⟨op, text, ⟨camel, eq⟩ | ⟨_, bad⟩⟩ := Then.ok h
    · rw [own op a (core.result.Result.Ok.inj eq).symm]
      exact camel_spoken camel (Record.StringMeaning.valid text)
    · cases bad
  split at h
  · exact read (fun _ _ e => by cases e; rfl) h
  split at h
  · exact read (fun _ _ e => by cases e; rfl) h
  · cases h

private theorem write_member_name {s r m v c w field} (plural : Utf8Valid r.plural.bytes.val)
    (h : WriteMember s r m v c (.Ok (w, field))) : field.name = c.name ∧ ∀ g, field.guard = some g → Spoken g.key := by
  obtain ⟨_, _, step⟩ := h
  obtain ⟨_, _, step⟩ := Then.ok step
  obtain ⟨guard, authz, step⟩ := Then.ok step
  cases guard with
  | none =>
    obtain ⟨name, same⟩ := member_child_name step
    exact ⟨name, fun g e => by rw [same] at e; cases e⟩
  | some _ =>
    rcases step with ⟨_, bad⟩ | ⟨_, step⟩
    · cases bad
    obtain ⟨p, made, step⟩ := Then.ok step
    obtain ⟨name, same⟩ := member_child_name step
    refine ⟨name, fun g e => ?_⟩
    rw [same] at e; cases e
    rcases made with ⟨_, bad⟩ | ⟨_, made⟩
    · cases bad
    obtain ⟨_, ⟨_, eq, spelled⟩, same⟩ := Then.ok made
    cases eq; cases same
    exact spoken_qualified plural (authz_spoken authz) spelled

private theorem shape_row_named {s r m v w row} (names : FieldsKnown s) (plural : Utf8Valid r.plural.bytes.val) (hm : m ∈ s.messages.val)
    (h : ShapeRow s r m v (.Ok (w, row))) :
    ∀ x ∈ row.val, Written x := by
  exact (Goes.keeps
    (fun xs st => (∀ x ∈ st.2.val, Written x) ∧ ∀ c ∈ xs, c ∈ m.fields.val)
    (fun c _ _ _ inv step => by
      obtain ⟨⟨_, field⟩, write, _, eq, same⟩ := Then.ok step
      cases same
      refine ⟨?_, fun y hy => inv.2 y (List.mem_cons_of_mem _ hy)⟩
      intro x hx
      rw [eq] at hx
      rcases List.mem_append.mp hx with old | last
      · exact inv.1 x old
      · cases List.mem_singleton.mp last
        obtain ⟨name, guard⟩ := write_member_name plural write
        refine ⟨?_, guard⟩
        rw [name]
        have short := names m hm c (inv.2 c List.mem_cons_self)
        unfold DescriptorSize.Short DescriptorSize.limit at short
        omega)
    ⟨by simp, fun _ hc => hc⟩ h).1

private theorem node_named {s r v id t} (names : FieldsKnown s) (plural : Utf8Valid r.plural.bytes.val)
    (prior : ∀ ms ∈ v.1.val, ∀ x ∈ ms.val, Written x)
    (h : Node s r v id (.Ok t)) :
    ∀ ms ∈ t.1.val, ∀ x ∈ ms.val, Written x := by
  obtain ⟨_ | m, lookup, step⟩ := h
  · cases step
  obtain ⟨⟨_, row⟩, rowRead, _, eq, same⟩ := Then.ok step
  cases same
  intro ms hms
  rw [eq] at hms
  rcases List.mem_append.mp hms with old | last
  · exact prior ms old
  · cases List.mem_singleton.mp last
    rw [Scan.Lookup] at lookup
    exact shape_row_named names plural lookup.mem rowRead

private theorem shape_walk_named {s r v i answer} (names : FieldsKnown s) (plural : Utf8Valid r.plural.bytes.val)
    (h : ShapeWalk s r v i answer) :
    (∀ ms ∈ v.1.val, ∀ x ∈ ms.val, Written x) →
    ∀ sh, answer = .Ok sh → ∀ ms ∈ sh.messages.val, ∀ x ∈ ms.val, Written x := by
  induction h with
  | done _ => intro prior _ eq; cases eq; exact prior
  | err _ _ => intro _ _ eq; cases eq
  | next _ node _ ih => intro prior sh eq; exact ih (node_named names plural prior node) sh eq

private theorem shape_writer_ok {s input r a w} (cols : ValidColumnNames s) (names : FieldsKnown s)
    (plural : Utf8Valid r.plural.bytes.val) (hi : input ∈ s.messages.val)
    (ha : ∀ p, PathOf a.binding p → Utf8Valid p.bytes.val)
    (h : ShapeWriter s input r a (.Ok (some w))) :
    (Utf8Valid w.body.bytes.val ∧ ∀ p, PathOf w.binding p → Utf8Valid p.bytes.val) ∧
      BindingReads.Named w ∧ ∀ p ∈ AllGuards w.shape.messages.val, Spoken p.key := by
  have finish {body op flag} (step : FinishWriter s r a body op flag (.Ok (some w))) :
      Utf8Valid body.bytes.val →
      (Utf8Valid w.body.bytes.val ∧ ∀ p, PathOf w.binding p → Utf8Valid p.bytes.val) ∧
        BindingReads.Named w ∧ ∀ p ∈ AllGuards w.shape.messages.val, Spoken p.key := by
    intro hbody
    obtain ⟨sh, built, eq⟩ := Then.ok step
    cases eq
    have all := shape_walk_named names plural built (by simp) sh rfl
    refine ⟨⟨hbody, ha⟩, fun ms hm x hx => (all ms hm x hx).1, fun p hp => ?_⟩
    obtain ⟨ms, hm, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨x, hx, guard⟩ := List.mem_filterMap.mp hp
    exact (all ms hm x hx).2 p guard
  have bodyOk {c m} (hm : m ∈ s.messages.val) (step : WriterBody s r a c m (.Ok (some w))) :
      (Utf8Valid w.body.bytes.val ∧ ∀ p, PathOf w.binding p → Utf8Valid p.bytes.val) ∧
        BindingReads.Named w ∧ ∀ p ∈ AllGuards w.shape.messages.val, Spoken p.key := by
    obtain ⟨field, mf, path, hpath, rest⟩ := Then.ok step
    have hfield : Utf8Valid field.name.bytes.val := cols m hm field (message_field_mem mf)
    have hbody : Utf8Valid path.bytes.val := by
      split at hpath
      · exact utf8_item_path hfield hpath
      · exact hpath ▸ hfield
    cases c with
    | true => exact finish rest hbody
    | false =>
      obtain ⟨_, _, rest⟩ := rest
      obtain ⟨_, _, rest⟩ := Then.ok rest
      exact finish rest hbody
  have reqOk {c} (step : WriterRequest s input r a c (.Ok (some w))) :
      (Utf8Valid w.body.bytes.val ∧ ∀ p, PathOf w.binding p → Utf8Valid p.bytes.val) ∧
        BindingReads.Named w ∧ ∀ p ∈ AllGuards w.shape.messages.val, Spoken p.key := by
    unfold WriterRequest at step
    split at step
    · obtain ⟨child, hc, rest⟩ := Then.ok step
      exact bodyOk (child_mem hc) rest
    · exact bodyOk hi step
  unfold ShapeWriter at h
  cases op : a.operation <;> rw [op] at h <;> first | exact reqOk h | cases h

/-! ## Address, requirement and batch path validity -/

private theorem body_name_valid {s m r path} (cols : ValidColumnNames s) (hm : m ∈ s.messages.val)
    (hr : Utf8Valid r.name_field.bytes.val) (h : BodyName s m r (.Ok path)) :
    Utf8Valid path.bytes.val := by
  obtain ⟨body, mf, rest⟩ := Then.ok h
  obtain ⟨_, _, _, word, eq⟩ := Then.ok rest
  cases eq
  exact utf8_qualified (cols m hm body (message_field_mem mf)) hr word

private theorem address_paths {s input r op a} (cols : ValidColumnNames s) (hi : input ∈ s.messages.val)
    (hr : Utf8Valid r.name_field.bytes.val) (h : AddressRule s input r op (.Ok a)) :
    ∀ p, PathOf a.binding p → Utf8Valid p.bytes.val := by
  cases op with
  | Get | Delete =>
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, eq⟩ := Then.ok h
    cases eq
    intro p hp
    rcases hp with e | e | e <;> cases e
    exact Utf8Valid.of_ascii (by decide)
  | List | Create =>
    obtain ⟨_, _, h⟩ := h
    obtain ⟨target, pt, eq⟩ := Then.ok h
    cases eq
    intro p hp
    rcases pt with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨_, _, h⟩ := Then.ok h
      obtain ⟨_, _, teq⟩ := Then.ok h
      cases teq
      rcases hp with e | e | e <;> cases e
      exact Utf8Valid.of_ascii (by decide)
    · rcases h with ⟨_, teq⟩ | ⟨_, bad⟩
      · cases teq
        rcases hp with e | e | e <;> cases e
      · cases bad
  | Update =>
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨path, bn, eq⟩ := Then.ok h
    cases eq
    intro p hp
    rcases hp with e | e | e <;> cases e
    exact body_name_valid cols hi hr bn
  | BatchGet | BatchDelete =>
    obtain ⟨items, _, eq⟩ := Then.ok h
    cases eq
    intro p hp
    rcases hp with e | e | e <;> cases e
    split <;> exact Utf8Valid.of_ascii (by decide)
  | BatchCreate =>
    obtain ⟨ps, _, h⟩ := h
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, h⟩ := Then.ok h
    have done : CreateItem r ps (.Ok a) := by
      rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨_, _, h⟩ := Then.ok h
        obtain ⟨_, _, h⟩ := Then.ok h
        exact h
      · exact h
    rcases done with ⟨_, eq⟩ | ⟨_, eq⟩ <;> cases eq <;> intro p hp <;>
      rcases hp with e | e | e <;> cases e
    exact Utf8Valid.of_ascii (by decide)
  | BatchUpdate =>
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨child, hc, rest⟩ := Then.ok h
    obtain ⟨_, _, rest⟩ := Then.ok rest
    obtain ⟨nested, bn, path, ip, eq⟩ := Then.ok rest
    cases eq
    intro p hp
    rcases hp with e | e | e <;> cases e
    exact utf8_item_path (body_name_valid cols (child_mem hc) hr bn) ip

private theorem condition_path_valid {s input r cond} (h : ConditionPath s input r (.Ok cond)) :
    ∀ c, cond = some c → Utf8Valid c.bytes.val := by
  obtain ⟨path, read, ⟨_, eq⟩ | ⟨_, h⟩⟩ := Then.ok h
  · cases eq
    intro _ hc
    cases hc
  obtain ⟨_, _, h⟩ := Then.ok h
  rcases h with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, eq⟩⟩⟩
  · cases bad
  · cases bad
  · cases bad
  cases eq
  intro c hc
  cases hc
  exact Record.StringMeaning.valid read

private theorem body_default_valid {s input stated rs cs id path}
    (cols : ValidColumnNames s) (resNames : ValidResourceNames rs) (hi : input ∈ s.messages.val)
    (sub : ∀ c ∈ cs, c ∈ input.fields.val)
    (h : BodyDefault s input stated rs cs (.Ok (id, path))) : Utf8Valid path.bytes.val := by
  induction cs with
  | nil =>
    rcases h with ⟨_, bad⟩ | ⟨_, h⟩
    · cases bad
    obtain ⟨_, _, eq⟩ := Then.ok h
    cases eq
    exact Utf8Valid.of_ascii (by decide)
  | cons c cs ih =>
    have tail := fun h' => ih (fun x hx => sub x (List.mem_cons_of_mem _ hx)) h'
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · cases ty : c.type_name with
      | none => rw [ty] at h; exact tail h
      | some message =>
        rw [ty] at h
        obtain ⟨_ | res, lookup, step⟩ := h
        · exact tail step
        · obtain ⟨_, _, _, word, rest⟩ := Then.ok step
          obtain ⟨_, _, rest⟩ := Then.ok rest
          rcases rest with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, eq⟩⟩⟩
          · cases bad
          · cases bad
          · cases bad
          · cases eq
            rw [ResourceMessage, Scan.Lookup] at lookup
            exact utf8_qualified (cols input hi c (sub c List.mem_cons_self))
              (resNames res lookup.mem).1 word
    · exact tail h

private theorem default_target_valid {s input stated rs id path}
    (cols : ValidColumnNames s) (resNames : ValidResourceNames rs) (hi : input ∈ s.messages.val)
    (h : DefaultTarget s input stated rs (.Ok (id, path))) : Utf8Valid path.bytes.val := by
  have refPath {target parent} (hr : DefaultReference s input stated rs target parent (.Ok (id, path))) :
      path = target := by
    obtain ⟨_, _, hr⟩ := Then.ok hr
    obtain ⟨ref, _, hr⟩ := Then.ok hr
    unfold ResolveType at hr
    rcases hr with ⟨_, hr⟩ | ⟨_, hr⟩
    · cases ref with
      | none => cases hr
      | some _ => cases hr; rfl
    · cases ref with
      | none =>
        obtain ⟨_, _, eq⟩ := Then.ok hr
        cases eq; rfl
      | some _ =>
        rcases hr with ⟨_, bad⟩ | ⟨_, hr⟩
        · cases bad
        obtain ⟨_, _, eq⟩ := Then.ok hr
        cases eq; rfl
  rcases h with ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
  · rw [refPath h]; exact Utf8Valid.of_ascii (by decide)
  · rw [refPath h]; exact Utf8Valid.of_ascii (by decide)
  · exact body_default_valid cols resNames hi (fun _ hc => hc) h

private theorem explicit_path_eq {s input field stated parent rs id path n}
    (h : ExplicitPath s input field stated parent rs (.Ok (id, path, n))) : path = field := by
  have resolveOk {ref m}
      (hrt : ResolveType rs stated ref (fun i => Ok (i, field, m)) (.Ok (id, path, n))) :
      path = field := by
    unfold ResolveType at hrt
    rcases hrt with ⟨_, hrt⟩ | ⟨_, hrt⟩
    · cases ref with
      | none => cases hrt
      | some _ => cases hrt; rfl
    · cases ref with
      | none =>
        obtain ⟨_, _, eq⟩ := Then.ok hrt
        cases eq; rfl
      | some _ =>
        rcases hrt with ⟨_, bad⟩ | ⟨_, hrt⟩
        · cases bad
        obtain ⟨_, _, eq⟩ := Then.ok hrt
        cases eq; rfl
  obtain ⟨⟨_, _⟩, _, h⟩ := Then.ok h
  rcases h with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, h⟩⟩
  · cases bad
  · cases bad
  obtain ⟨_, _, _, _, sup⟩ := Then.ok h
  rcases sup with ⟨_, bad⟩ | ⟨_, sup⟩
  · cases bad
  exact resolveOk sup

private theorem target_kind_path {s m path parent target}
    (h : TargetKind s m path parent (.Ok target)) :
    ∀ p, (target = .Resource p ∨ target = .Parent p ∨ target = .ParentOf p) → p = path := by
  rcases h with ⟨_, eq⟩ | ⟨_, ⟨_, eq⟩ | ⟨_, h⟩⟩
  · cases eq; intro p hp; rcases hp with e | e | e <;> cases e
  · cases eq; intro p hp; rcases hp with e | e | e <;> cases e; rfl
  · obtain ⟨_, _, h⟩ := Then.ok h
    rcases h with ⟨_, eq⟩ | ⟨_, eq⟩ <;> cases eq <;> intro p hp <;>
      rcases hp with e | e | e <;> cases e <;> rfl

private theorem requirement_plural_valid {rs id api plural} (resNames : ValidResourceNames rs)
    (h : RequirementPlural rs id api (.Ok plural)) : Utf8Valid plural.bytes.val := by
  have ordinary (h : PluralFor rs id (.Ok plural)) : Utf8Valid plural.bytes.val := by
    obtain ⟨r, mem, ⟨_, bad⟩ | ⟨_, eq⟩⟩ := FromResource.ok h
    · cases bad
    cases eq; exact (resNames r mem).2
  cases api with
  | none => exact ordinary h
  | some _ =>
    obtain ⟨_, _, ⟨_, eq⟩ | ⟨_, h⟩⟩ := h
    · cases eq; exact .of_ascii (by decide)
    · exact ordinary h

private theorem requirement_paths {s rs api input rec req}
    (cols : ValidColumnNames s) (resNames : ValidResourceNames rs) (hi : input ∈ s.messages.val)
    (h : RequirementRule s rs api input rec (.Ok req)) :
    (∀ p, PathOf req.binding p → Utf8Valid p.bytes.val) ∧
    (∀ cond, req.condition = some cond → Utf8Valid cond.bytes.val) ∧ Spoken req.permission.key := by
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨access, _, h⟩ := Then.ok h
  obtain ⟨op, opRead, ⟨camel, h⟩ | ⟨_, bad⟩⟩ := Then.ok h
  case inr => cases bad
  obtain ⟨vars, _, h⟩ := Then.ok h
  obtain ⟨stated, _, h⟩ := Then.ok h
  obtain ⟨field, fread, ⟨_, bad⟩ | ⟨_, h⟩⟩ := Then.ok h
  · cases bad
  have hfield : Utf8Valid field.bytes.val := Record.StringMeaning.valid fread
  have done {root} (ht : TargetRequirement s input rs api rec access op vars stated field root (.Ok req)) :
      (∀ p, PathOf req.binding p → Utf8Valid p.bytes.val) ∧
      (∀ cond, req.condition = some cond → Utf8Valid cond.bytes.val) ∧ Spoken req.permission.key := by
    rcases ht with ⟨_, bad⟩ | ⟨_, ht⟩
    · cases bad
    obtain ⟨cond, hcond, ht⟩ := Then.ok ht
    obtain ⟨⟨id, path, n⟩, htarget, ht⟩ := Then.ok ht
    have hbound := correlated_ok ht
    obtain ⟨_, _, hbound⟩ := Then.ok hbound
    obtain ⟨_, _, hbound⟩ := Then.ok hbound
    obtain ⟨target, htk, hbound⟩ := Then.ok hbound
    obtain ⟨plural, hplural, hbound⟩ := Then.ok hbound
    obtain ⟨_, spelled, eq⟩ := hbound
    cases eq
    have hpath : Utf8Valid path.bytes.val := by
      rcases htarget with ⟨_, hrt⟩ | ⟨_, ⟨_, hrt⟩ | ⟨_, hrt⟩⟩
      · obtain ⟨_, _, eq'⟩ := Then.ok hrt; cases eq'; exact .nil
      · obtain ⟨⟨_, _⟩, defT, hrt⟩ := Then.ok hrt
        rcases hrt with ⟨_, hrt⟩ | ⟨_, eq'⟩
        · obtain ⟨_, _, ⟨_, bad⟩ | ⟨_, eq'⟩⟩ := Then.ok hrt
          · cases bad
          cases eq'; exact default_target_valid cols resNames hi defT
        cases eq'; exact default_target_valid cols resNames hi defT
      · rw [explicit_path_eq hrt]; exact hfield
    exact ⟨fun p hp => (target_kind_path htk p hp) ▸ hpath, condition_path_valid hcond,
      spoken_qualified (requirement_plural_valid resNames hplural) (camel_spoken camel (Record.StringMeaning.valid opRead)) spelled⟩
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, h⟩ := Then.ok h
    exact done h
  · exact done h

private theorem container_name_valid {b name}
    (hb : ∀ p, PathOf b p → Utf8Valid p.bytes.val) (h : ContainerName b name) :
    Utf8Valid name.bytes.val := by
  unfold ContainerName at h
  cases ht : b.target with
  | Root =>
    simp only [TargetPath, ht] at h
    subst name
    exact Utf8Valid.of_ascii (by decide)
  | Resource p | Parent p | ParentOf p =>
    simp only [TargetPath, ht] at h
    obtain ⟨_ | part, hc, eq⟩ := h
    · subst name; exact Utf8Valid.of_ascii (by decide)
    · subst name
      exact utf8_container_at (hb p (by simp [PathOf, ht])) hc

private theorem include_binding_valid {v b w}
    (prior : ∀ t ∈ v.val, Utf8Valid t.bytes.val)
    (hb : ∀ p, PathOf b p → Utf8Valid p.bytes.val)
    (h : IncludeBinding v b w) : ∀ t ∈ w.val, Utf8Valid t.bytes.val := by
  unfold IncludeBinding at h
  split at h
  · obtain ⟨name, cn, ins⟩ := h
    rcases ins with ⟨_, eq⟩ | ⟨_, z, eq, same⟩
    · cases eq; exact prior
    · cases same
      intro t ht
      rw [eq] at ht
      rcases List.mem_append.mp ht with old | last
      · exact prior t old
      · cases List.mem_singleton.mp last
        exact container_name_valid hb cn
  · cases h; exact prior

private theorem containers_valid {m initial} (base : MethodPaths m) (h : Containers m initial) :
    ∀ t ∈ initial.val, Utf8Valid t.bytes.val := by
  obtain ⟨mid, rows, last⟩ := h
  have midOk : ∀ t ∈ mid.val, Utf8Valid t.bytes.val :=
    (Goes.keeps (fun xs v => (∀ t ∈ v.val, Utf8Valid t.bytes.val) ∧
        ∀ r ∈ xs, r ∈ m.requirements.val)
      (fun r _ _ _ inv step => by
        obtain ⟨next, inc, eq⟩ := step
        cases eq
        exact ⟨include_binding_valid inv.1 (base.requirements r (inv.2 r List.mem_cons_self)).1 inc,
          fun y hy => inv.2 y (List.mem_cons_of_mem _ hy)⟩)
      ⟨by simp, fun _ hr => hr⟩ rows).1
  cases addr : m.address with
  | none => rw [addr] at last; cases last; exact midOk
  | some a =>
    rw [addr] at last
    exact include_binding_valid midOk (base.address a addr) last

private theorem batch_paths {s svc rpc rs input output base decl vars batch}
    (cols : ValidColumnNames s) (hi : input ∈ s.messages.val) (baseOk : MethodPaths base)
    (h : BatchRule s svc rpc rs input output base decl vars (.Ok batch)) :
    ∀ cfg, batch = some cfg →
      Utf8Valid cfg.items.bytes.val ∧
      (∀ b p, cfg.parent = some b → PathOf b p → Utf8Valid p.bytes.val) ∧
      (∀ id, cfg.item_id = some id → Utf8Valid id.bytes.val) := by
  obtain ⟨initial, cont, names, itemsFor, rest⟩ := h
  have namesOk : ∀ t ∈ names.val, Utf8Valid t.bytes.val := by
    rcases itemsFor with ⟨_, rep⟩ | ⟨_, eq⟩
    · intro t ht
      unfold RepeatedFields NamesWhere at rep
      rw [rep, List.mem_map] at ht
      obtain ⟨c, hc, rfl⟩ := ht
      exact cols input hi c (List.mem_filter.mp hc).1
    · cases eq
      exact containers_valid baseOk cont
  obtain ⟨mode, _, body⟩ := Then.ok rest
  have findParentOk {parent} (hp : BatchParent s base input rs vars (.Ok parent)) :
      ∀ b p, parent = some b → PathOf b p → Utf8Valid p.bytes.val := by
    have fromFind {id} (hf : FindParent rs vars id (.Ok parent)) :
        ∀ b p, parent = some b → PathOf b p → Utf8Valid p.bytes.val := by
      obtain ⟨_ | r, _, step⟩ := hf
      · cases step
      obtain ⟨_, _, eq⟩ := step
      cases eq
      intro b p hb hpath
      cases hb
      rcases hpath with e | e | e <;> cases e
      exact Utf8Valid.of_ascii (by decide)
    obtain ⟨_ | c, _, step⟩ := hp
    · cases step; intro _ _ hb; cases hb
    cases addr : base.address with
    | some a =>
      rw [addr] at step
      obtain ⟨_, _, step⟩ := Then.ok step
      obtain ⟨_, _, step⟩ := Then.ok step
      exact fromFind step
    | none =>
      rw [addr] at step
      rcases step with ⟨_, eq⟩ | ⟨_, ⟨_, eq⟩ | ⟨_, step⟩⟩
      · cases eq; intro _ _ hb; cases hb
      · cases eq; intro _ _ hb; cases hb
      obtain ⟨opt, _, step⟩ := Then.ok step
      rcases opt with _ | ⟨id, _ | _⟩
      · cases step; intro _ _ hb; cases hb
      · cases step; intro _ _ hb; cases hb
      · rcases step with ⟨_, step⟩ | ⟨_, eq⟩
        · exact fromFind step
        · cases eq; intro _ _ hb; cases hb
  have chosenIdOk {child id} (hc : ChosenId base child rs id) :
      ∀ name, id = some name → Utf8Valid name.bytes.val := by
    rcases hc with ⟨_, h⟩ | ⟨_, eq⟩
    · obtain ⟨_, _, _ | r, _, step⟩ := h
      · cases step; intro _ hn; cases hn
      obtain ⟨name, hn, _ | c, _, step⟩ := step
      · cases step; intro _ he; cases he
      dsimp only at step
      split at step
      · intro x hx
        cases step; cases hx
        obtain ⟨_, _, ⟨uv, ev⟩ | ⟨_, ev⟩⟩ := hn
        · exact ev ▸ uv
        · rw [ev]; exact .nil
      · cases step; intro _ he; cases he
    · cases eq; intro _ hn; cases hn
  intro cfg hcfg
  rcases body with ⟨_, eq⟩ | ⟨_, items, atItems, child, _, rest⟩
  · cases eq; cases hcfg
  have hitems : Utf8Valid items.bytes.val := namesOk items (List.mem_of_getElem? atItems)
  cases child with
  | none =>
    obtain ⟨_, _, rest⟩ := rest
    obtain ⟨parent, bp, eq⟩ := Then.ok rest
    cases eq; cases hcfg
    exact ⟨hitems, findParentOk bp, by simp⟩
  | some ch =>
    obtain ⟨_, _, rest⟩ := Then.ok rest
    obtain ⟨id, cid, _, _, fb⟩ := rest
    obtain ⟨parent, bp, eq⟩ := Then.ok fb
    cases eq; cases hcfg
    exact ⟨hitems, findParentOk bp, chosenIdOk cid⟩

/-! ## Standard, explicit, local and imported methods -/

private theorem checks_spoken {m : descriptor.Method} (own : ∀ r ∈ m.requirements.val, Spoken r.permission.key)
    (guards : ∀ p ∈ GuardPermissions m.writer, Spoken p.key) : ∀ p ∈ ChecksOf m, Spoken p.key := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp; exact own r hr
  · exact guards p hp

private theorem standard_inputs {s svc rpc rs path pkg opts m}
    (cols : ValidColumnNames s) (names : FieldsKnown s) (resNames : ValidResourceNames rs)
    (read : StandardMethod (LayoutOf s svc rpc rs) s rpc path pkg opts rs (.Ok m)) :
    MethodPaths m ∧ MethodNamed m := by
  rcases read with ⟨_, read⟩ | ⟨_, bad⟩
  case inr => cases bad
  obtain ⟨_ | input, inputLookup, read⟩ := read
  · cases read
  obtain ⟨_ | output, _, read⟩ := read
  · cases read
  obtain ⟨found, matched, read⟩ := Then.ok read
  obtain ⟨⟨_, a⟩, rfl, ⟨_, bad⟩ | ⟨_, r, here, read⟩⟩ := Then.ok read
  · cases bad
  obtain ⟨_, _, _, _, here', _, addr⟩ := Identified.at matched
  cases here.symm.trans here'
  have hi : input ∈ s.messages.val := by rw [Scan.Lookup] at inputLookup; exact inputLookup.mem
  obtain ⟨hr, plural⟩ := resNames r (List.mem_of_getElem? here)
  obtain ⟨vars, _, ⟨_, read⟩ | ⟨_, bad⟩⟩ := Then.ok read
  case inr => cases bad
  have aPaths : ∀ p, PathOf (WithVariables a vars).binding p → Utf8Valid p.bytes.val :=
    fun p hp => address_paths cols hi hr addr p (pathOf_withVariables.mp hp)
  have finish (reqsRead : StandardRequirements (LayoutOf s svc rpc rs) s rpc path input output r a.operation
      (WithVariables a vars) vars (.Ok m)) : MethodPaths m ∧ MethodNamed m := by
    obtain ⟨key, own, reqsRead⟩ := reqsRead
    obtain ⟨extra, up, reqs, reqsEq, reqsRead⟩ := Then.ok reqsRead
    obtain ⟨writer, hw, reqsRead⟩ := Then.ok reqsRead
    obtain ⟨batch, hbatch, eq⟩ := Then.ok reqsRead
    cases eq
    have reqsOk : ∀ req ∈ reqs.val,
        (∀ p, PathOf req.binding p → Utf8Valid p.bytes.val) ∧
        (∀ cond, req.condition = some cond → Utf8Valid cond.bytes.val) ∧ Spoken req.permission.key := by
      rw [reqsEq]
      cases extra with
      | none =>
        intro req mem
        simp [RequirementsOf] at mem
        subst req
        exact ⟨aPaths, by simp, standard_spoken plural own⟩
      | some ex =>
        intro req mem
        simp [RequirementsOf] at mem
        rcases mem with rfl | rfl
        · exact ⟨aPaths, by simp, standard_spoken plural own⟩
        · have onParent {flag enabled}
              (hp : OnParent r (WithVariables a vars) flag enabled (.Ok (some req)))
              (hflag : Utf8Valid flag.bytes.val) :
              (∀ p, PathOf req.binding p → Utf8Valid p.bytes.val) ∧
              (∀ cond, req.condition = some cond → Utf8Valid cond.bytes.val) ∧ Spoken req.permission.key := by
            unfold OnParent at hp
            cases ht : (WithVariables a vars).binding.target <;> rw [ht] at hp <;>
              try solve | cases hp
            rename_i targetPath
            rcases hp with ⟨_, _, made, same⟩ | ⟨_, bad⟩
            · cases same
              refine ⟨?_, ?_, standard_spoken plural made⟩
              · intro p hp'
                rcases hp' with e | e | e <;> cases e
                exact aPaths targetPath (by simp [PathOf, ht])
              · intro cond hc; cases hc; exact hflag
            · cases bad
          unfold Upsert at up
          cases opEq : (WithVariables a vars).operation <;> rw [opEq] at up
          case Update =>
            obtain ⟨_, _, hp⟩ := Then.ok up
            exact onParent hp (Utf8Valid.of_ascii (by decide))
          case BatchUpdate =>
            obtain ⟨_, _, hp⟩ := Then.ok up
            obtain ⟨_, _, hp⟩ := Then.ok hp
            exact onParent hp (Utf8Valid.of_ascii (by decide))
          all_goals cases up
    have writerOk : (∀ w, writer = some w →
        Utf8Valid w.body.bytes.val ∧ ∀ p, PathOf w.binding p → Utf8Valid p.bytes.val) ∧
        (∀ w, writer = some w → BindingReads.Named w) ∧ ∀ p ∈ GuardPermissions writer, Spoken p.key := by
      cases writer with
      | none => exact ⟨by simp, by simp, by simp [GuardPermissions]⟩
      | some w =>
        have ⟨wp, wn, guards⟩ := shape_writer_ok cols names plural hi aPaths hw
        exact ⟨fun _ e => by cases e; exact wp, fun _ e => by cases e; exact wn, guards⟩
    let base := StandardBase rpc path a.operation (WithVariables a vars) reqs writer
    have basePaths : MethodPaths base :=
      ⟨fun r m => ⟨(reqsOk r m).1, (reqsOk r m).2.1⟩, fun _ e => by cases e; exact aPaths, by simp [base, StandardBase], writerOk.1,
        checks_spoken (fun r m => (reqsOk r m).2.2) writerOk.2.2⟩
    exact ⟨methodPaths_with_batch basePaths (batch_paths cols hi basePaths hbatch),
      writerOk.2.1⟩
  obtain ⟨_, _, ⟨_, check⟩ | ⟨_, done⟩⟩ := Then.ok read
  · obtain ⟨_, _, done⟩ := Then.ok check
    exact finish done
  · exact finish done

private theorem explicit_inputs {s available api svc rpc own path opts free m}
    (cols : ValidColumnNames s) (names : FieldsKnown s)
    (ownNames : ValidResourceNames own) (availNames : ValidResourceNames available)
    (read : DeclaredMethod (Explicit s available api svc rpc own) s rpc path opts free (.Ok m)) :
    MethodPaths m ∧ MethodNamed m := by
  obtain ⟨_ | input, inputLookup, read⟩ := read
  · cases read
  obtain ⟨_ | output, _, read⟩ := read
  · cases read
  have hi : input ∈ s.messages.val := by rw [Scan.Lookup] at inputLookup; exact inputLookup.mem
  obtain ⟨records, _, ⟨_, bad⟩ | ⟨_, read⟩⟩ := Then.ok read
  · cases bad
  obtain ⟨rs, reqsRead, ⟨_, bad⟩ | ⟨_, read⟩⟩ := Then.ok read
  · cases bad
  have reqsOk : ∀ r ∈ rs.val,
      (∀ p, PathOf r.binding p → Utf8Valid p.bytes.val) ∧
      (∀ cond, r.condition = some cond → Utf8Valid cond.bytes.val) ∧ Spoken r.permission.key := by
    have inv := Goes.keeps (fun _ v => ∀ r ∈ v.val,
        (∀ p, PathOf r.binding p → Utf8Valid p.bytes.val) ∧
        (∀ cond, r.condition = some cond → Utf8Valid cond.bytes.val) ∧ Spoken r.permission.key)
      (fun rec _ _ _ good step => ?_) (by simp) reqsRead
    · exact inv
    obtain ⟨req, hreq, _, eq, same⟩ := Then.ok step
    cases same
    intro x hx
    rw [eq] at hx
    rcases List.mem_append.mp hx with old | last
    · exact good x old
    · cases List.mem_singleton.mp last
      exact requirement_paths cols availNames hi hreq
  have afterAttach {base} (baseOk : MethodPaths base) (baseNamed : MethodNamed base)
      (h : AttachDeclared (Explicit s available api svc rpc own) input output opts free base (.Ok m)) :
      MethodPaths m ∧ MethodNamed m := by
    obtain ⟨attached, hatt, _, _, h⟩ := Then.ok h
    have ⟨attPaths, attNamed⟩ : MethodPaths attached ∧ MethodNamed attached := by
      rcases hatt.ok with rfl | ⟨_, r, _, a, vars, writer, idx, addr, hw, rfl⟩
      · exact ⟨baseOk, baseNamed⟩
      · obtain ⟨hrName, plural⟩ := ownNames r (List.mem_of_getElem? idx)
        have aPaths : ∀ p, PathOf (SetVars a vars).binding p → Utf8Valid p.bytes.val :=
          fun p hp => address_paths cols hi hrName addr p (pathOf_setVars.mp hp)
        have writerOk : (∀ w, writer = some w →
            Utf8Valid w.body.bytes.val ∧ ∀ p, PathOf w.binding p → Utf8Valid p.bytes.val) ∧
            (∀ w, writer = some w → BindingReads.Named w) ∧ ∀ p ∈ GuardPermissions writer, Spoken p.key := by
          cases writer with
          | none => exact ⟨by simp, by simp, by simp [GuardPermissions]⟩
          | some w =>
            have ⟨wp, wn, guards⟩ := shape_writer_ok cols names plural hi aPaths hw
            exact ⟨fun _ e => by cases e; exact wp, fun _ e => by cases e; exact wn, guards⟩
        exact ⟨⟨baseOk.requirements, fun _ e => by cases e; exact aPaths, baseOk.batch, writerOk.1,
            checks_spoken (fun r m => baseOk.keys _ (List.mem_append_left _ (List.mem_map.mpr ⟨r, m, rfl⟩))) writerOk.2.2⟩,
          writerOk.2.1⟩
    obtain ⟨batch, hbatch, rest⟩ := Then.ok h
    rcases rest with ⟨_, _, _, ⟨_, bad⟩ | ⟨_, done⟩⟩ | ⟨_, done⟩
    · cases bad
    · obtain ⟨_, _, eq⟩ := done; cases eq
      exact ⟨⟨attPaths.requirements, attPaths.address, batch_paths cols hi attPaths hbatch, attPaths.writer, attPaths.keys⟩, attNamed⟩
    · obtain ⟨_, _, eq⟩ := done; cases eq
      exact ⟨⟨attPaths.requirements, attPaths.address, batch_paths cols hi attPaths hbatch, attPaths.writer, attPaths.keys⟩, attNamed⟩
  have baseOk (filter : Option descriptor.Permission) :
      MethodPaths (BaseDeclared rpc path rs filter) ∧ MethodNamed (BaseDeclared rpc path rs filter) :=
    ⟨⟨fun r m => ⟨(reqsOk r m).1, (reqsOk r m).2.1⟩, by simp [BaseDeclared], by simp [BaseDeclared], by simp [BaseDeclared],
        checks_spoken (fun r m => (reqsOk r m).2.2) (by simp [GuardPermissions, BaseDeclared])⟩,
      by simp [MethodNamed, BaseDeclared]⟩
  obtain ⟨_, _, ⟨_, read⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, _, _, read⟩⟩⟩ := Then.ok read
  · exact afterAttach (baseOk _).1 (baseOk _).2 read
  · cases bad
  obtain ⟨_, _, read⟩ := Then.ok read
  exact afterAttach (baseOk _).1 (baseOk _).2 read

private theorem local_method_inputs {s available api svc required own rpc m}
    (cols : ValidColumnNames s) (names : FieldsKnown s)
    (ownNames : ValidResourceNames own) (availNames : ValidResourceNames available)
    (read : RpcMeaning s (MethodReaders s available api) svc required own rpc (.Ok m)) :
    MethodPaths m ∧ MethodNamed m := by
  obtain ⟨_, _, _, _, _, _, read⟩ := read
  obtain ⟨opt, _, read⟩ := Then.ok read
  cases opt with
  | none =>
    rcases read with ⟨_, bad⟩ | ⟨_, done⟩
    · cases bad
    · exact methodPaths_residual done
  | some _ =>
    obtain ⟨_, _, read⟩ := Then.ok read
    obtain ⟨_, _, read⟩ := Then.ok read
    obtain ⟨_, _, read⟩ := Then.ok read
    rcases read with ⟨_, ⟨_, bad⟩ | ⟨_, read⟩⟩ | ⟨_, read⟩
    · cases bad
    · obtain ⟨_, _, read⟩ := Then.ok read
      obtain ⟨_, _, _, _, standard⟩ := Then.ok read
      exact standard_inputs cols names ownNames standard
    rcases read with ⟨_, ⟨_, bad⟩ | ⟨_, done⟩⟩ | ⟨_, ⟨_, ⟨_, bad⟩ | ⟨_, done⟩⟩ | ⟨_, bad⟩⟩
    · cases bad
    · exact methodPaths_residual done
    · cases bad
    · exact explicit_inputs cols names ownNames availNames done
    · cases bad

private theorem imported_method_inputs {p own available advisory e m}
    (cols : ValidColumnNames p.schema) (names : FieldsKnown p.schema)
    (ownNames : ValidResourceNames own) (availNames : ValidResourceNames available)
    (read : ImportedMethod p.schema (ReadImportsWith MethodReaders p own available) advisory e (.Ok m)) :
    MethodPaths m ∧ MethodNamed m := by
  obtain ⟨⟨_, _⟩, _, _ | svc, _, read⟩ := Then.ok read
  · cases read
  obtain ⟨_ | rpc, _, read⟩ := read
  · cases read
  rcases read with ⟨_, done⟩ | ⟨_, read⟩
  · exact methodPaths_residual done
  obtain ⟨out, read, eq⟩ := read
  cases out
  case Err =>
    cases advisory <;> cases eq
    exact methodPaths_unknown rpc e.method
  cases eq
  unfold ImportedDeclaration at read
  cases authz : e.authz <;> rw [authz] at read
  · cases read
  obtain ⟨_, _, ⟨_, bad⟩ | ⟨_, read⟩⟩ := Then.ok read
  · cases bad
  obtain ⟨_, _, read⟩ := Then.ok read
  obtain ⟨_, _, read⟩ := Then.ok read
  rcases read with ⟨_, ⟨_, bad⟩ | ⟨_, done⟩⟩ | ⟨_, ⟨_, ⟨_, bad⟩ | ⟨_, done⟩⟩ | ⟨_, bad⟩⟩
  · cases bad
  · exact methodPaths_residual done
  · cases bad
  · obtain ⟨_, _, done⟩ := done
    obtain ⟨_, roster, done⟩ := Then.ok done
    exact explicit_inputs cols names (roster.all ownNames fun _ _ _ _ _ read => resource_name_valid read) availNames done
  · cases bad

/-- What every way of reading a method guarantees, every method has. -/
theorem all_methods_prop {P : descriptor.Method → Prop}
    {s ms advisory readers required locals entries explicit methods}
    (localRead : MethodsOf s ms advisory readers (.Ok (required, locals, entries)))
    (resolved : Resolve s explicit advisory locals entries (.Ok methods))
    (unknownOk : ∀ rpc path, P (UnknownMethod rpc path))
    (localBound : ∀ svc ∈ s.services.val, ∀ req f, s.files.val[svc.file.val]? = some f →
      ∀ own, LocalResources s f.package (.Ok own) → ∀ rpc ∈ svc.methods.val, ∀ m,
        RpcMeaning s readers svc req own rpc (.Ok m) → P m)
    (importedBound : ∀ e ∈ entries.val, ∀ m, ImportedMethod s explicit advisory e (.Ok m) → P m) :
    ∀ m ∈ methods.val, P m := by
  let Good := fun v : MethodList => ∀ m ∈ v.val, P m
  have extend {v : MethodList} {m w} (prior : Good v) (ok : P m)
      (h : Adds v m Ok (.Ok w)) : Good w := by
    obtain ⟨_, eq, same⟩ := h
    cases same
    intro x mem
    rw [eq] at mem
    rcases List.mem_append.mp mem with old | last
    · exact prior x old
    · cases List.mem_singleton.mp last
      exact ok
  have inv := Goes.through localRead (fun st => Good st.1) (by simp [Good])
    (fun _ _ _ _ prior step => ?_)
  · obtain ⟨_, good, eq⟩ := inv
    cases eq
    have complete := Goes.through resolved Good good (fun e he _ _ prior step => ?_)
    · obtain ⟨_, done, eq⟩ := complete
      cases eq
      exact done
    obtain ⟨_, read, added⟩ := Then.ok step
    exact extend prior (importedBound e he _ read) added
  obtain ⟨svc, here, step⟩ := step
  obtain ⟨_, steps, step⟩ := Then.ok step
  obtain ⟨_, _, done⟩ := Then.ok step
  cases done
  obtain ⟨f, file, steps⟩ := steps
  obtain ⟨own, loc, steps⟩ := Then.ok steps
  have members := Goes.through steps Good prior (fun rpc atRpc _ _ good st => ?_)
  · obtain ⟨_, ok, eq⟩ := members
    cases eq
    exact ok
  obtain ⟨answer, decl, append⟩ := st
  cases answer with
  | Ok method =>
    exact extend good (localBound svc (List.mem_of_getElem? here) _ f file own loc rpc atRpc _ decl) append
  | Err _ =>
    cases advisory with
    | false => cases append
    | true =>
      obtain ⟨_, _, added⟩ := append
      exact extend good (unknownOk rpc _) added

/-! ## Unpacking `CatalogMeaning` -/

theorem unpack_roster {p ms own available advisory methods}
    (roster : MethodRoster MethodReaders p ms own available advisory (.Ok methods)) :
    ∃ b locals entries,
      MethodsOf p.schema ms advisory (MethodReaders p.schema available p.logical)
        (.Ok (b, locals, entries)) ∧
      Resolve p.schema (ReadImportsWith MethodReaders p own available) advisory locals entries
        (.Ok methods) := by
  obtain ⟨⟨b, locals, entries⟩, read, imports⟩ := Then.ok roster
  refine ⟨b, locals, entries, read, ?_⟩
  simp only [ImportedRoster] at imports
  obtain ⟨_, _, _, _, h⟩ := Then.ok imports
  have done {xs} (served : Served p xs (.Ok methods)) : methods = xs := by
    rcases served with ⟨_, ⟨_, eq⟩ | ⟨_, bad⟩⟩ | ⟨_, eq⟩
    · cases eq; rfl
    · cases bad
    · cases eq; rfl
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, read, served⟩ := Then.ok h
    rw [done served]
    exact read
  · obtain ⟨_, read, served⟩ := Then.ok h
    rw [done served]
    exact read

theorem unpack_guarded {bytes service tags lite p ms own available}
    (h : Guarded bytes service tags lite (.Ok (p, ms, own, available))) :
    (∃ raw package a, Declares bytes tags (.Ok raw) ∧
      p.schema = { raw with extension_package := package, core_client := lite, annotators := a }) ∧
    LocalResources p.schema p.package (.Ok p.resources) ∧
    Members p (.Ok ms) ∧
    Combined ms (.Ok own) ∧
    AvailableResources p.schema own (.Ok available) := by
  obtain ⟨⟨_, _, _, _⟩, supply, h⟩ := Then.ok h
  obtain ⟨⟨⟩, _, same⟩ := Then.ok h
  cases same
  obtain ⟨⟨_, _, _⟩, combine, supply⟩ := Then.ok supply
  obtain ⟨_, resources, same⟩ := Then.ok supply
  cases same
  obtain ⟨⟨_, _⟩, collect, combine⟩ := Then.ok combine
  obtain ⟨_, merged, same⟩ := Then.ok combine
  cases same
  obtain ⟨_, selected, collect⟩ := Then.ok collect
  obtain ⟨_, members, same⟩ := Then.ok collect
  cases same
  obtain ⟨⟨s, i⟩, config, _, _, _, _, decls⟩ := Then.ok selected
  obtain ⟨_, _, decls⟩ := Then.ok decls
  obtain ⟨_, loc, decls⟩ := Then.ok decls
  obtain ⟨_, _, eq⟩ := Then.ok decls
  cases eq
  have cfgSrc : ∃ raw package a, Declares bytes tags (.Ok raw) ∧
      s = { raw with extension_package := package, core_client := lite, annotators := a } := by
    obtain ⟨⟨_, _⟩, loc, rest⟩ := Then.ok config
    obtain ⟨_, _, a, _, eq⟩ := Then.ok rest
    cases eq
    obtain ⟨raw, decl, _ | _, _, loc⟩ := Then.ok loc
    · cases loc
    obtain ⟨package, _, same⟩ := Then.ok loc
    cases same
    exact ⟨raw, package, a, decl, rfl⟩
  exact ⟨cfgSrc, loc, members, merged, resources⟩

theorem catalog_method_inputs {bytes service tags advisory lite c}
    (h : SchemaRules.CatalogMeaning SchemaRules.MethodReaders bytes service tags advisory lite (.Ok c)) :
    ∀ d ∈ c.methods.val, MethodPaths d ∧ MethodNamed d := by
  have ⟨_, _, _, facts⟩ := catalog_facts h
  obtain ⟨⟨p, own, available, methods⟩, interpret, final⟩ := Then.ok h
  obtain ⟨⟨_, ms, _, _⟩, guarded, interpret⟩ := Then.ok interpret
  obtain ⟨_, roster, eq⟩ := Then.ok interpret
  cases eq
  obtain ⟨⟨raw, package, _, decl, config⟩, loc, members, combined, refsAvail⟩ := unpack_guarded guarded
  obtain ⟨_, _, entries, localRead, resolved⟩ := unpack_roster roster
  obtain ⟨_, _, final⟩ := Then.ok final
  obtain ⟨_, ⟨_, _⟩ | ⟨_, bad⟩, final⟩ := Then.ok final
  case inr => cases bad
  obtain ⟨_, refs, final⟩ := Then.ok final
  obtain ⟨_, _, _, _, refs⟩ := Then.ok refs
  obtain ⟨_, _, final⟩ := Then.ok final
  obtain ⟨_, ⟨_, _⟩ | ⟨_, bad⟩, eq⟩ := Then.ok final
  case inr => cases bad
  cases eq
  have cols : ValidColumnNames p.schema := by
    intro m hm
    rw [config] at hm
    exact declared_column_utf8 decl m hm
  have names : FieldsKnown p.schema := facts.schema.names
  have ownNames : ValidResourceNames own :=
    combined_resource_names (member_sources loc members) combined
  have availNames : ValidResourceNames available :=
    available_resource_names ownNames refsAvail
  exact all_methods_prop (P := fun d => MethodPaths d ∧ MethodNamed d) localRead resolved
    methodPaths_unknown
    (fun _ _ _ _ _ ownLocal locLocal _ _ _ hr =>
      local_method_inputs cols names (local_resource_names locLocal) availNames hr)
    (fun _ _ _ hr =>
      imported_method_inputs cols names ownNames availNames hr)

#print axioms catalog_method_inputs

end AuthzProof.Binder
