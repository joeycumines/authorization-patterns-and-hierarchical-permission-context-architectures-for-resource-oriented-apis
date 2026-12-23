module
public import AuthzProof.ContextJsonContexts
public import AuthzProof.ContextWireMessages

/-! §4.1, §4.4. The two ProtoJSON messages of a permission context exchange,
    decoded from any bytes at all. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.ContextJson
open Triple ContextWire
open JsonDecimal (Denotes)

/-- Bytes that are one JSON document answer by its fields. Any others are malformed. -/
def Message {α : Type} (fields : json.Document → Answer α → Prop) (bytes : List Std.U8) (out : Answer α) : Prop :=
  (∃ doc, JsonRules.Reads (JsonRules.arrayLimit true) bytes doc ∧ fields doc out) ∨
  ((¬ ∃ doc, JsonRules.Reads (JsonRules.arrayLimit true) bytes doc) ∧ out = .Err .MalformedWire)

theorem document_unique {bytes : Slice Std.U8} {d e} (h : JsonRules.Reads (JsonRules.arrayLimit true) bytes.val d)
    (g : JsonRules.Reads (JsonRules.arrayLimit true) bytes.val e) : d = e :=
  core.result.Result.Ok.inj (Result.ok.inj (((JsonRules.parse_ok_iff bytes true d).mpr h).symm.trans ((JsonRules.parse_ok_iff bytes true e).mpr g)))

theorem sole_message {α : Type} {fields : json.Document → Answer α → Prop} (inner : ∀ doc, Sole (fields doc)) (bytes : Slice Std.U8) :
    Sole (Message fields bytes.val) := by
  rintro a b (⟨d, r, h⟩ | ⟨none, h⟩) (⟨e, s, g⟩ | ⟨none', g⟩)
  · cases document_unique r s; exact inner _ _ _ h g
  · exact (none' ⟨_, r⟩).elim
  · exact (none ⟨_, s⟩).elim
  · exact h.trans g.symm

/-- Refuse what is too large, parse the rest, and read the fields of the document. -/
theorem message_total {α : Type} {fields : json.Document → Answer α → Prop} (input : Slice Std.U8)
    {body : json.Document → Result (Answer α)}
    (reads : ∀ doc, JsonRules.Reads (JsonRules.arrayLimit true) input.val doc → Runs1 (body doc) (fields doc)) :
    Runs1 (if Slice.len input > (⟨4194304, by decide⟩ : Std.Usize) then .ok (.Err .TooLarge) else do
      let r ← json.parse input true
      match r with
      | .Ok doc => body doc
      | .Err _ => .ok (.Err .MalformedWire)) (Sized (Message fields) input.val) := by
  rcases size_cases input with ⟨big, over⟩ | ⟨fits, over⟩
  · exact ⟨_, by rw [ite_eq_left over], .inl ⟨big, rfl⟩⟩
  rw [ite_eq_right over]
  suffices h : Runs1 _ (Message fields input.val) from h.imp fun _ ⟨e, l⟩ => ⟨e, .inr ⟨fits, l⟩⟩
  rcases Classical.em (∃ doc, JsonRules.Reads (JsonRules.arrayLimit true) input.val doc) with ⟨doc, h⟩ | none
  · rw [(JsonRules.parse_ok_iff input true doc).mpr h, bind_ok]
    exact (reads doc h).imp fun _ ⟨e, l⟩ => ⟨e, .inl ⟨doc, h, l⟩⟩
  · obtain ⟨err, eq⟩ := (JsonRules.parse_refuses_iff input true).mpr none
    rw [eq, bind_ok]
    exact ⟨_, rfl, .inr ⟨none, rfl⟩⟩

/-! ## Query -/

/-- A request may leave its profile unspecified, by name or by zero. -/
def Unset : json.Value → Prop
  | .String t => t.bytes.val = (bytes% "PROFILE_UNSPECIFIED").val
  | .Number raw => Denotes raw.val 0
  | _ => False

def AskedIs (v : json.Value) (p : context.Profile) : Prop := (Unset v ∧ p = .GrantShaped) ∨ ProfileIs v p

theorem Unset.not_named {v p} (h : Unset v) (g : ProfileIs v p) : False := by
  cases v with
  | Null | Bool _ | Array _ | Object _ => exact h
  | Number raw => have := Denotes.unique h g; cases p <;> exact absurd this (by decide)
  | String t =>
    have g : t.bytes.val ∈ profileWords p := g
    rw [show t.bytes.val = _ from h] at g
    cases p <;> exact absurd g (by decide)

theorem AskedIs.unique {v a b} (h : AskedIs v a) (g : AskedIs v b) : a = b := by
  rcases h with ⟨u, rfl⟩ | h <;> rcases g with ⟨w, rfl⟩ | g
  · rfl
  · exact (u.not_named g).elim
  · exact (w.not_named h).elim
  · exact ProfileIs.unique (v := v) h g

/-- The profile asked for. None is grant-shaped. -/
def AskedAt (doc : json.Document) : Option Std.Usize → Answer context.Profile → Prop
  | none => (· = .Ok .GrantShaped)
  | some i => Node doc i fun v => Decided (AskedIs v) .UnknownProfile

theorem sole_asked (doc o) : Sole (AskedAt doc o) := by
  cases o
  · exact sole_eq _
  · exact sole_node fun _ => sole_decided fun _ _ => AskedIs.unique

private theorem asked_named {v : json.Value} (light : JsonParse.own v ≤ 8388608) (not : ¬ Unset v) :
    Runs1 (context.codec.parse_profile_value v) (Decided (AskedIs v) .UnknownProfile) := by
  obtain ⟨r, run, law⟩ := profile_total v light
  refine ⟨r, run, ?_⟩
  cases r with
  | Ok p => exact .inr law
  | Err e => exact ⟨law.1, fun ⟨p, h⟩ => h.elim (fun h => not h.1) fun h => law.2 ⟨p, h⟩⟩

theorem asked_total (v : json.Value) (light : JsonParse.own v ≤ 8388608) :
    Runs1 (context.codec.request_profile v) (Decided (AskedIs v) .UnknownProfile) := by
  unfold context.codec.request_profile
  cases v with
  | Null | Bool _ | Array _ | Object _ => exact asked_named light id
  | Number raw =>
    obtain ⟨o, run, law⟩ := number_total raw (by simp only [JsonParse.own] at light; omega)
    have law := law 0 (by decide)
    simp only [run, bind_ok]
    cases o with
    | none => exact asked_named light fun h => by obtain ⟨_, h, _⟩ := law.mpr h; cases h
    | some w =>
      obtain ⟨n, bound⟩ := w
      dsimp only
      split
      · rename_i h; cases h; exact ⟨_, rfl, .inl ⟨law.mp ⟨_, rfl, rfl⟩, rfl⟩⟩
      · rename_i a
        exact asked_named light fun h => by
          obtain ⟨_, h, same⟩ := law.mpr h; cases h; change n = 0 at same; subst same; exact a _ rfl
  | String t =>
    simp only [alloc.string.String.as_str, bind_ok, text_eq]
    by_cases h : t.bytes.val = (bytes% "PROFILE_UNSPECIFIED").val
    · exact ⟨.Ok .GrantShaped, by simp [h], .inl ⟨h, rfl⟩⟩
    · obtain ⟨r, run, law⟩ := asked_named light h
      exact ⟨r, by simpa [h, context.codec.json_enum_number] using run, law⟩

def Few (items : List Std.Usize) (r : Answer Unit) : Prop := r = if items.length ≤ 1024 then .Ok () else .Err .InvalidQuery

/-- In a query a bad anchor is the caller's mistake, not one context's. -/
def AnchorsAsked (doc : json.Document) (items : List Std.Usize) : Answer Names → Prop
  | .Ok all => Each (AnchorAt doc) items (.Ok all)
  | .Err e => ∃ e', Each (AnchorAt doc) items (.Err e') ∧ e = queryError e'

theorem sole_anchors_asked (doc items) : Sole (AnchorsAsked doc items) := by
  have one := sole_each (sole_anchor_at doc) items
  intro a b h g
  cases a <;> cases b
  · exact one _ _ h g
  · obtain ⟨_, g, _⟩ := g; cases one (.Ok _) _ h g
  · obtain ⟨_, h, _⟩ := h; cases one _ (.Ok _) h g
  · obtain ⟨_, h, rfl⟩ := h; obtain ⟨_, g, rfl⟩ := g
    cases one _ _ h g; rfl

def QueryAt (doc : json.Document) : Answer context.Query → Prop :=
  Then (Pairs_ doc doc.root) fun pairs =>
    Then (Field doc pairs.val (bytes% "service").val (bytes% "service").val) fun service =>
    Then (Field doc pairs.val (bytes% "anchors").val (bytes% "anchors").val) fun anchors =>
    Then (Field doc pairs.val (bytes% "maxProfile").val (bytes% "max_profile").val) fun maximum =>
    Then (Field doc pairs.val (bytes% "minSnapshotToken").val (bytes% "min_snapshot_token").val) fun floor =>
    Then (TextField doc service) fun service => Then (Items doc anchors) fun items =>
    Then (Few items.val) fun _ => Then (AnchorsAsked doc items.val) fun anchors =>
    Then (AskedAt doc maximum) fun maximum => Then (TextField doc floor) fun floor =>
      QueryAnswer service anchors maximum (some floor)
abbrev QueryJson := Sized (Message QueryAt)

theorem sole_query_at (doc) : Sole (QueryAt doc) :=
  (sole_pairs _ _).stage fun _ => (sole_field _ _ _ _).stage fun _ => (sole_field _ _ _ _).stage fun _ =>
  (sole_field _ _ _ _).stage fun _ => (sole_field _ _ _ _).stage fun _ => (sole_text_field _ _).stage fun _ =>
  (sole_items _ _).stage fun _ => (sole_eq _).stage fun _ => (sole_anchors_asked _ _).stage fun _ =>
  (sole_asked _ _).stage fun _ => (sole_text_field _ _).stage fun _ => sole_query_answer _ _ _ _

theorem query_json_total (input : Slice Std.U8) :
    Runs1 (context.codec.Query.decode_protojson input) (QueryJson input.val) := by
  unfold context.codec.Query.decode_protojson
  refine message_total input fun doc parsed => ?_
  have sound := Sound.of_reads parsed
  refine object_stage sound.root (fun pairs a => ?_) (fun _ => rfl)
  have led := sound.led a
  refine stage_bind (field_total doc pairs _ _ led) (fun service f => ?_) (fun _ => rfl)
  refine stage_bind (field_total doc pairs _ _ led) (fun anchors g => ?_) (fun _ => rfl)
  refine stage_bind (field_total doc pairs _ _ led) (fun maximum k => ?_) (fun _ => rfl)
  refine stage_bind (field_total doc pairs _ _ led) (fun floor l => ?_) (fun _ => rfl)
  have f := f.inside led; have g := g.inside led; have k := k.inside led; have l := l.inside led
  refine stage_bind (text_field_total f) (fun service _ => ?_) (fun _ => rfl)
  refine stage_bind (items_total g) (fun items m => ?_) (fun _ => rfl)
  have count : (Slice.len items > (⟨1024, by decide⟩ : Std.Usize)) ↔ 1024 < items.val.length := by
    change 1024 < items.len.val ↔ _; rw [Slice.len_val]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  by_cases many : Slice.len items > (⟨1024, by decide⟩ : Std.Usize)
  · rw [ite_eq_left many]
    exact stage_err (by rw [Few, ite_eq_right (by have := count.mp many; omega)]) rfl
  rw [ite_eq_right many]
  refine stage_ok (a := ()) (by rw [Few, ite_eq_left (by have := mt count.mpr many; omega)]) ?_
  obtain ⟨⟨r, acc⟩, run, all, law, same⟩ := anchors_filled sound items (m.here sound)
  rw [run, bind_ok]
  cases all with
  | Err e =>
    cases same
    refine stage_err (read := AnchorsAsked doc items.val) (e := queryError e) ⟨e, law, rfl⟩ ?_
    cases e <;> rfl
  | Ok anchors =>
  cases same
  refine stage_ok (read := AnchorsAsked doc items.val) law ?_
  have finish : ∀ service anchors maximum, Runs1 (do
      let r ← context.codec.json_string_field doc floor
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue floor => context.codec.decoded_query service anchors maximum (some floor)
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual context.Query (core.convert.FromSame context.ContextError) residual)
      (Then (TextField doc floor) fun floor => QueryAnswer service anchors maximum (some floor)) := fun service anchors maximum =>
    stage_bind (text_field_total l) (fun floor _ => total (query_finish_spec service anchors maximum (some floor)) trivial) (fun _ => rfl)
  cases maximum with
  | none => exact stage_ok (read := AskedAt doc none) (a := .GrantShaped) rfl (finish _ _ _)
  | some i => exact node_stage sound (k i rfl) asked_total (fun maximum _ => finish _ _ _) (fun _ => rfl)

/-- §4.1. Every byte string has one answer: the query it spells in ProtoJSON,
    or the first refusal in the order the fields are read. -/
theorem query_json_exact (input : Slice Std.U8) (r : Answer context.Query) :
    context.codec.Query.decode_protojson input = .ok r ↔ QueryJson input.val r :=
  exact_of (query_json_total input) (sole_sized _ (sole_message sole_query_at input)) r

/-! ## Response -/

/-- The text of an instant. -/
def ExpiryAt (doc : json.Document) (i : Std.Usize) : Answer freshness.Timestamp → Prop :=
  Then (Text doc i) fun t => Decided (InstantIs t) .MalformedWire

theorem sole_expiry_at (doc i) : Sole (ExpiryAt doc i) := (sole_text _ _).stage fun _ => sole_decided fun _ _ => InstantIs.unique

def ContextsIn (doc : json.Document) (items : List Std.Usize) (out : Answer (Vec context.Context × Std.Usize)) : Prop :=
  ContextsAt doc items ([], []) (plain out)

theorem sole_contexts_in (doc items) : Sole (ContextsIn doc items) := by
  intro a b h g
  have same := sole_contexts_at _ _ _ _ _ h g
  rcases a with ⟨cs, n⟩ | e <;> rcases b with ⟨ds, m⟩ | f <;> simp only [plain] at same
  · have := core.result.Result.Ok.inj same
    rw [Prod.mk.injEq] at this
    rw [Slice.val_inj this.1, UScalar.val_inj this.2]
  · cases same
  · cases same
  · exact congrArg core.result.Result.Err (core.result.Result.Err.inj same)

def ResponseAt (doc : json.Document) : Answer context.Response → Prop :=
  Then (Pairs_ doc doc.root) fun pairs =>
    Then (Field doc pairs.val (bytes% "service").val (bytes% "service").val) fun service =>
    Then (Field doc pairs.val (bytes% "descriptorEtag").val (bytes% "descriptor_etag").val) fun etag =>
    Then (Field doc pairs.val (bytes% "subjectContextId").val (bytes% "subject_context_id").val) fun subject =>
    Then (Field doc pairs.val (bytes% "snapshotToken").val (bytes% "snapshot_token").val) fun token =>
    Then (Field doc pairs.val (bytes% "expireTime").val (bytes% "expire_time").val) fun expires =>
    Then (Field doc pairs.val (bytes% "profile").val (bytes% "profile").val) fun profile =>
    Then (Field doc pairs.val (bytes% "keySets").val (bytes% "key_sets").val) fun sets =>
    Then (Field doc pairs.val (bytes% "contexts").val (bytes% "contexts").val) fun contexts =>
    Then (TextField doc service) fun service => Then (TextField doc etag) fun etag =>
    Then (TextField doc subject) fun subject => Then (TextField doc token) fun token =>
    Then (Needed .MalformedWire (ExpiryAt doc) expires) fun expires =>
    Then (Needed .UnknownProfile (fun i => Node doc i fun v => Decided (ProfileIs v) .UnknownProfile) profile) fun profile =>
    Then (Items doc sets) fun sets => Then (Each (KeySetAt doc) sets.val) fun sets =>
    Then (TableChecked sets.val) fun _ =>
    Then (Items doc contexts) fun contexts => Then (ContextsIn doc contexts.val) fun contexts r =>
      r = .Ok ⟨⟨service, etag, subject, token, expires⟩, profile, sets, contexts.1, contexts.2⟩
abbrev ResponseJson := Sized (Message ResponseAt)

theorem sole_response_at (doc) : Sole (ResponseAt doc) :=
  (sole_pairs _ _).stage fun _ => (sole_field _ _ _ _).stage fun _ => (sole_field _ _ _ _).stage fun _ =>
  (sole_field _ _ _ _).stage fun _ => (sole_field _ _ _ _).stage fun _ => (sole_field _ _ _ _).stage fun _ =>
  (sole_field _ _ _ _).stage fun _ => (sole_field _ _ _ _).stage fun _ => (sole_field _ _ _ _).stage fun _ =>
  (sole_text_field _ _).stage fun _ => (sole_text_field _ _).stage fun _ => (sole_text_field _ _).stage fun _ =>
  (sole_text_field _ _).stage fun _ => (sole_needed (sole_expiry_at doc) _).stage fun _ =>
  (sole_needed (fun _ => sole_node fun v => sole_decided fun _ _ h g => ProfileIs.unique (v := v) h g) _).stage fun _ =>
  (sole_items _ _).stage fun _ => (sole_each (sole_key_set_at doc) _).stage fun _ => (sole_table _).stage fun _ =>
  (sole_items _ _).stage fun _ => (sole_contexts_in _ _).stage fun _ => sole_eq _

private theorem expiry_stage {β : Type} {doc : json.Document} (sound : Sound doc) {i} (h : Here doc i)
    {k : Answer freshness.Timestamp → Result (Answer β)} {next : freshness.Timestamp → Answer β → Prop}
    (ok : ∀ a, Runs1 (k (.Ok a)) (next a)) (err : ∀ e, k (.Err e) = .ok (.Err e)) :
    Runs1 (do
      let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice json.Value) doc.nodes i
      let r ← context.codec.json_text v
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue t => do
        let r ← context.codec.parse_ts_text t
        k r
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β (core.convert.FromSame context.ContextError) residual)
      (Then (ExpiryAt doc i) next) := by
  obtain ⟨v, a⟩ := h.at_
  have light := sound.light v (List.mem_of_getElem? a)
  rw [a.index, bind_ok]
  cases v with
  | String t =>
    obtain ⟨r, run, law⟩ := instant_total t (by simp only [JsonParse.own] at light; omega)
    simp only [context.codec.json_text, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, run]
    cases r with
    | Ok at_ => exact stage_ok (read := ExpiryAt doc i) (.ok a law) (ok at_)
    | Err e => exact stage_err (read := ExpiryAt doc i) (.ok a law) (err e)
  | Null | Bool _ | Number _ | Object _ | Array _ =>
    exact stage_err (read := ExpiryAt doc i) (e := .MalformedWire) (.err ⟨rfl, fun ⟨_, b⟩ => by cases a.unique b⟩) rfl

theorem response_json_total (input : Slice Std.U8) :
    Runs1 (context.codec.Response.decode_protojson input) (ResponseJson input.val) := by
  unfold context.codec.Response.decode_protojson
  refine message_total input fun doc parsed => ?_
  have sound := Sound.of_reads parsed
  refine object_stage sound.root (fun pairs a => ?_) (fun _ => rfl)
  have led := sound.led a
  refine stage_bind (field_total doc pairs _ _ led) (fun service f1 => ?_) (fun _ => rfl)
  refine stage_bind (field_total doc pairs _ _ led) (fun etag f2 => ?_) (fun _ => rfl)
  refine stage_bind (field_total doc pairs _ _ led) (fun subject f3 => ?_) (fun _ => rfl)
  refine stage_bind (field_total doc pairs _ _ led) (fun token f4 => ?_) (fun _ => rfl)
  refine stage_bind (field_total doc pairs _ _ led) (fun expires f5 => ?_) (fun _ => rfl)
  refine stage_bind (field_total doc pairs _ _ led) (fun profile f6 => ?_) (fun _ => rfl)
  refine stage_bind (field_total doc pairs _ _ led) (fun sets f7 => ?_) (fun _ => rfl)
  refine stage_bind (field_total doc pairs _ _ led) (fun contexts f8 => ?_) (fun _ => rfl)
  refine stage_bind (text_field_total (f1.inside led)) (fun service _ => ?_) (fun _ => rfl)
  refine stage_bind (text_field_total (f2.inside led)) (fun etag _ => ?_) (fun _ => rfl)
  refine stage_bind (text_field_total (f3.inside led)) (fun subject _ => ?_) (fun _ => rfl)
  refine stage_bind (text_field_total (f4.inside led)) (fun token _ => ?_) (fun _ => rfl)
  have f5 := f5.inside led; have f6 := f6.inside led; have f7 := f7.inside led; have f8 := f8.inside led
  cases expires with
  | none => exact stage_err rfl rfl
  | some expires =>
  refine expiry_stage sound (f5 _ rfl) (fun expires => ?_) (fun _ => rfl)
  cases profile with
  | none => exact stage_err rfl rfl
  | some profile =>
  refine node_stage sound (f6 _ rfl) profile_total (fun profile _ => ?_) (fun _ => rfl)
  refine stage_bind (items_total f7) (fun items m => ?_) (fun _ => rfl)
  refine list_stage (key_sets_filled sound items (m.here sound)) (fun sets _ => ?_) (fun _ _ => rfl)
  refine stage_bind (table_total sets) (fun _ _ => ?_) (fun _ => rfl)
  refine stage_bind (items_total f8) (fun items m => ?_) (fun _ => rfl)
  obtain ⟨⟨r, contexts, dropped⟩, run, out, law, told⟩ := contexts_at_total sound items (m.here sound) (m.small sound)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [run, bind_ok]
  cases out with
  | Err e => cases told; exact stage_err (read := ContextsIn doc items.val) law rfl
  | Ok p =>
    obtain ⟨cs, n⟩ := p
    obtain ⟨rfl, rfl, rfl⟩ := told
    exact stage_ok (read := ContextsIn doc items.val) (a := (contexts, dropped)) law ⟨_, rfl, rfl⟩

/-- §4.4. The same for a response. Its contexts are kept or counted as
    dropped one by one; every other fault refuses the whole message. -/
theorem response_json_exact (input : Slice Std.U8) (r : Answer context.Response) :
    context.codec.Response.decode_protojson input = .ok r ↔ ResponseJson input.val r :=
  exact_of (response_json_total input) (sole_sized _ (sole_message sole_response_at input)) r

end AuthzProof.ContextJson

#print axioms AuthzProof.ContextJson.query_json_exact
#print axioms AuthzProof.ContextJson.response_json_exact
