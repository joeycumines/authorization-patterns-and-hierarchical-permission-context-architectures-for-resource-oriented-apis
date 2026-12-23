module
public import AuthzProof.ContextJsonShape
public import AuthzProof.ContextJsonMessages
public import AuthzProof.ContextWireTrip

/-! §4.4. Whatever the ProtoJSON encoders write, the decoders read back, under
    the same premises on what a sender may send as the binary encoding has. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.ContextJson
open Triple
open ContextWire (Answer Then Keep ListReads Each ScopeSendable ClaimSendable ContextSendable KeySetSendable QuerySendable ResponseSendable
  Named Apart named_text claims_all Seen Taken Path rootName string_ext)

/-! ## Reading an object's fields back -/

private theorem held_filter {doc : json.Document} {camel snake : List Std.U8} {pairs : Pairs} {es : List Entry} (h : List.Forall₂ (Held doc) pairs es) :
    List.Forall₂ (Held doc) (pairs.filter fun p => decide (p.1.bytes.val = camel) || decide (p.1.bytes.val = snake))
      (es.filter fun e => decide (e.key = camel) || decide (e.key = snake)) := by
  induction h with
  | nil => exact .nil
  | @cons p e ps es one _ ih =>
    simp only [List.filter_cons, one.1]
    split
    · exact .cons one ih
    · exact ih

theorem field_held {doc : json.Document} {camel snake : List Std.U8} {pairs : Pairs} {es : List Entry} (h : List.Forall₂ (Held doc) pairs es) {e : Entry}
    (one : (es.filter fun e => decide (e.key = camel) || decide (e.key = snake)) = [e]) :
    ∃ j, Field doc pairs camel snake (.Ok (some j)) ∧ e.means doc j := by
  have kept := held_filter (camel := camel) (snake := snake) h
  rw [one] at kept
  generalize list : pairs.filter _ = ps at kept
  cases kept with | @cons p _ _ _ first none =>
  cases none
  have all : named camel snake pairs = [p.2] := by rw [named, list]; rfl
  refine ⟨p.2, ⟨by rw [all]; simp, ?_⟩, first.2.2⟩
  rw [all]; simp [List.find?, first.2.1]

theorem field_missing {doc : json.Document} {camel snake : List Std.U8} {pairs : Pairs} {es : List Entry} (h : List.Forall₂ (Held doc) pairs es)
    (gone : (es.filter fun e => decide (e.key = camel) || decide (e.key = snake)) = []) : Field doc pairs camel snake (.Ok none) := by
  have kept := held_filter (camel := camel) (snake := snake) h
  rw [gone] at kept
  generalize list : pairs.filter _ = ps at kept
  cases kept
  have all : named camel snake pairs = [] := by rw [named, list]; rfl
  exact ⟨by rw [all]; simp, by rw [all]; rfl⟩

/-- A member whose value is spelled. -/
structure Ready (h : Nat) where
  entry : Entry
  bare : Bare entry.key
  spelled : Spelled h entry.bytes entry.means

def ready {h k : Nat} {bytes : Bytes} {means : Means} (key : Vec Std.U8) (bare : Bare key.val) (s : Spelled k bytes means) (le : k ≤ h) : Ready h :=
  ⟨⟨key.val, bytes, means⟩, bare, s.deep le⟩

/-- An object's text, from what each member's value means. -/
theorem object_text {h : Nat} (e : Ready h) (es : List (Ready h)) (few : es.length < 4096) :
    Spelled (h + 1) (object ((e :: es).map fun m => (m.entry.key, m.entry.bytes))) fun doc i =>
      ∃ pairs, At doc i (.Object pairs) ∧ List.Forall₂ (Held doc) pairs.val ((e :: es).map (·.entry)) := by
  have := object_spelled e.entry (es.map (·.entry)) (fun m k => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp (show m ∈ (e :: es).map (·.entry) from k)
    exact ⟨x.bare, x.spelled⟩) (by simpa using few)
  rwa [show (e.entry :: es.map (·.entry)).map Entry.spell = ((e :: es).map fun m => (m.entry.key, m.entry.bytes)).map fun m => member m.1 m.2 by
    rw [← List.map_cons (f := fun m : Ready h => m.entry), List.map_map, List.map_map]; rfl] at this

/-- A list whose items each read back is read back. -/
theorem array_text {α : Type} {spell : α → Bytes} {read : json.Document → Std.Usize → Answer α → Prop} {h : Nat} (xs : Vec α)
    (each : ∀ x ∈ xs.val, Spelled h (spell x) fun doc i => read doc i (.Ok x)) :
    Spelled (h + 1) (array (xs.val.map spell)) fun doc i => ∃ items, At doc i (.Array items) ∧ Each (read doc) items.val (.Ok xs) := by
  refine (array_spelled xs.val each).imp fun doc i ⟨items, at_, all⟩ => ⟨items, at_, ?_⟩
  change ListReads (read doc) items.val (.Ok xs.val)
  generalize items.val = is at all
  generalize xs.val = ys at all
  clear at_ each
  induction all with
  | nil => exact .empty
  | cons a _ ih => exact .readOne a.2 ih

/-! ## Names -/

private theorem path_text {n : name.Name} (ok : Named n) : Spelled 0 (quoted n.path.bytes.val) fun doc i => At doc i (.String n.path) :=
  quoted_spelled (named_text ok).2.2.1

theorem scope_text {s : context.Scope} (ok : ScopeSendable s) : Spelled 2 (scopeText s) fun doc i => ScopeAt doc i (.Ok s) := by
  cases s with
  | Root =>
    refine (object_text (h := 1) (ready (bytes% "serviceRoot") (by decide) empty_spelled (Nat.le_refl _)) [] (by decide)).imp fun doc i ⟨pairs, at_, held⟩ => ?_
    obtain ⟨j, found, inner, a, none⟩ := field_held (camel := (bytes% "serviceRoot").val) (snake := (bytes% "service_root").val) held rfl
    refine .ok (a := pairs) at_ (.ok found (.ok (field_missing held rfl) (.ok (field_missing held rfl) (.ok (a := inner) a ?_))))
    rw [ite_eq_left none]
  | Resource n =>
    refine (object_text (h := 1) (ready (bytes% "resource") (by decide) (path_text ok) (by decide)) [] (by decide)).imp fun doc i ⟨pairs, at_, held⟩ => ?_
    obtain ⟨j, found, text⟩ := field_held (camel := (bytes% "resource").val) (snake := (bytes% "resource").val) held rfl
    exact .ok (a := pairs) at_ (.ok (field_missing held rfl) (.ok found (.ok (field_missing held rfl) (.ok (a := n.path) text ⟨n, (named_text ok).2, rfl⟩))))
  | Collection n =>
    refine (object_text (h := 1) (ready (bytes% "collection") (by decide) (path_text ok) (by decide)) [] (by decide)).imp fun doc i ⟨pairs, at_, held⟩ => ?_
    obtain ⟨j, found, text⟩ := field_held (camel := (bytes% "collection").val) (snake := (bytes% "collection").val) held rfl
    exact .ok (a := pairs) at_ (.ok (field_missing held rfl) (.ok (field_missing held rfl) (.ok found (.ok (a := n.path) text ⟨n, (named_text ok).2, rfl⟩))))

theorem anchor_text {n : name.Name} (ok : Canonical n) : Spelled 2 (anchorText n) fun doc i => AnchorAt doc i (.Ok n) := by
  unfold anchorText
  by_cases root : n.segments.val = []
  · rw [ite_eq_left root]
    have empty : n.path.bytes.val = [] := by
      rcases ok with h | ⟨_, h⟩
      · exact h.2
      · exact (h.2.2.1 root).elim
    refine (scope_text (s := .Root) trivial).imp fun doc i h => .ok h ?_
    obtain ⟨path, segments⟩ := n
    exact congrArg core.result.Result.Ok (show name.Name.mk path segments = rootName by
      rw [string_ext (a := path) (b := Str.ofBytes []) empty, Slice.val_inj (s := segments) (t := Vec.new Str) root]; rfl)
  · rw [ite_eq_right root]
    exact (scope_text (s := .Resource n) (ok.elim (fun h => (root h.1).elim) id)).imp fun doc i h => .ok h rfl

/-! ## Values -/

theorem kind_text (k : context.Kind) : Spelled 0 (quoted (kindWord k).val) fun doc i => Node doc i (fun v => Decided (KindIs v) .InvalidContext) (.Ok k) :=
  (quoted_spelled (t := ⟨kindWord k⟩) (.of_ascii (by cases k <;> decide))).imp fun _ _ h => ⟨_, h, by change _ ∈ kindWords k; cases k <;> decide⟩

theorem profile_text (p : context.Profile) : Spelled 0 (quoted (profileWord p).val) fun doc i => ∃ v, At doc i v ∧ ProfileIs v p :=
  (quoted_spelled (t := ⟨profileWord p⟩) (.of_ascii (by cases p <;> decide))).imp fun _ _ h => ⟨_, h, by change _ ∈ profileWords p; cases p <;> decide⟩

theorem number_text (n : Std.I32) : Spelled 0 (decimal n.val) fun doc i => Node doc i (fun v => Decided (IntegerIs v) .MalformedWire) (.Ok n) :=
  (integer_spelled n).imp fun _ _ h => h

/-! ## Claims, key sets and contexts -/

theorem claim_text {g : context.Group} (ok : ClaimSendable g) : Spelled 4 (claimText g) fun doc i => ClaimAt doc i (.Ok g) := by
  refine (object_text (h := 3) (ready (bytes% "keySet") (by decide) (number_text g.key_set) (by decide))
    [ready (bytes% "kind") (by decide) (kind_text g.kind) (by decide), ready (bytes% "scope") (by decide) (scope_text ok.scope) (by decide),
      ready (bytes% "holes") (by decide) (array_text (read := ScopeAt) g.holes fun x m => scope_text (ok.holes x m)) (by decide)]
    (by simp)).imp fun doc i ⟨pairs, at_, held⟩ => ?_
  obtain ⟨a, fa, key⟩ := field_held (camel := (bytes% "keySet").val) (snake := (bytes% "key_set").val) held rfl
  obtain ⟨b, fb, kind⟩ := field_held (camel := (bytes% "kind").val) (snake := (bytes% "kind").val) held rfl
  obtain ⟨c, fc, scope⟩ := field_held (camel := (bytes% "scope").val) (snake := (bytes% "scope").val) held rfl
  obtain ⟨d, fd, items, holes, all⟩ := field_held (camel := (bytes% "holes").val) (snake := (bytes% "holes").val) held rfl
  exact .ok (a := pairs) at_ (.ok fc (.ok fa (.ok fb (.ok fd (.ok scope (.ok key (.ok (a := ()) (by rw [Positive, ite_eq_left ok.key])
    (.ok kind (.ok (a := items) holes (.ok all rfl))))))))))

theorem key_set_text {s : context.KeySet} (ok : KeySetSendable s) : Spelled 2 (keySetText s) fun doc i => KeySetAt doc i (.Ok s) := by
  refine (object_text (h := 1) (ready (bytes% "id") (by decide) (number_text s.id) (by decide))
    [ready (bytes% "keys") (by decide) (array_text (read := Text) s.keys fun x m => quoted_spelled (ok.keys x m).2) (by decide)]
    (by simp)).imp fun doc i ⟨pairs, at_, held⟩ => ?_
  obtain ⟨a, fa, id⟩ := field_held (camel := (bytes% "id").val) (snake := (bytes% "id").val) held rfl
  obtain ⟨b, fb, items, keys, all⟩ := field_held (camel := (bytes% "keys").val) (snake := (bytes% "keys").val) held rfl
  exact .ok (a := pairs) at_ (.ok fa (.ok fb (.ok id (.ok (a := ()) (by rw [Positive, ite_eq_left ok.id]) (.ok (a := items) keys (.ok all rfl))))))

/-- A context reads back whatever names earlier contexts took, as long as its own are new. -/
def ReadsAfter (c : context.Context) (doc : json.Document) (i : Std.Usize) : Prop :=
  ∀ taken : Taken, ¬ Seen taken.1 c.anchor → (∀ n ∈ c.requested_anchors.val, ¬ Seen taken.2 n) →
    ∃ out, ContextAt doc i taken (.Ok c, (taken.1 ++ [c.anchor], out)) ∧ ∀ n ∈ out, n ∈ taken.2 ∨ n ∈ c.requested_anchors.val

theorem context_text {c : context.Context} (ok : ContextSendable c) : Spelled 6 (contextText c) (ReadsAfter c) := by
  refine (object_text (h := 5) (ready (bytes% "anchor") (by decide) (anchor_text ok.anchor) (by decide))
    [ready (bytes% "claims") (by decide) (array_text (read := ClaimAt) c.claims fun x m => claim_text (ok.claims x m)) (by decide),
      ready (bytes% "descendantsOmitted") (by decide) (flag_spelled c.descendants_omitted) (by decide),
      ready (bytes% "requestedAnchors") (by decide) (array_text (read := AnchorAt) c.requested_anchors fun x m => anchor_text (ok.requested x m)) (by decide)]
    (by simp)).imp fun doc i ⟨pairs, at_, held⟩ => ?_
  intro taken free free'
  obtain ⟨a, fa, anchor⟩ := field_held (camel := (bytes% "anchor").val) (snake := (bytes% "anchor").val) held rfl
  obtain ⟨b, fb, groups, claims, every⟩ := field_held (camel := (bytes% "claims").val) (snake := (bytes% "claims").val) held rfl
  obtain ⟨d, fd, omits⟩ := field_held (camel := (bytes% "descendantsOmitted").val) (snake := (bytes% "descendants_omitted").val) held rfl
  obtain ⟨e, fe, names, asked, all⟩ := field_held (camel := (bytes% "requestedAnchors").val) (snake := (bytes% "requested_anchors").val) held rfl
  obtain ⟨out, claimed, from_⟩ := claims_all (seen := taken.2) (own := []) fun n m => .inl (free' n m)
  refine ⟨out, .ok (a := pairs) at_ (.ok fa (.ok fe (.ok fb (.ok fd (.ok anchor (.inr ⟨free, ?_⟩)))))), from_⟩
  exact .ok (a := names) asked (.ok all ⟨.Ok (), out, claimed, .ok (a := groups) claims (.ok every (.ok (a := c.descendants_omitted) ⟨_, omits, rfl⟩ rfl))⟩)

theorem contexts_text (cs : List context.Context) (apart : Apart cs) {doc : json.Document} {items : List Std.Usize} (taken : Taken)
    (free : ∀ c ∈ cs, ¬ Seen taken.1 c.anchor) (free' : ∀ c ∈ cs, ∀ n ∈ c.requested_anchors.val, ¬ Seen taken.2 n)
    (all : List.Forall₂ (fun j c => Shown (ReadsAfter c) doc j) items cs) : ContextsAt doc items taken (.Ok (cs, 0)) := by
  induction cs generalizing items taken with
  | nil => cases all; exact .done
  | cons c cs ih =>
    cases all with | cons a b =>
    obtain ⟨distinct, separate⟩ := apart
    rw [List.map_cons, List.nodup_cons] at distinct
    rw [List.pairwise_cons] at separate
    obtain ⟨out, reads, from_⟩ := a.2 taken (free c (by simp)) (free' c (by simp))
    refine .next (one := .Ok c) reads (fun e h => by cases h) (ih ⟨distinct.2, separate.2⟩ _ ?_ ?_ b)
    · intro d m seen
      simp only [Seen, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at seen
      rcases seen with h | h
      · exact free d (by simp [m]) h
      · exact distinct.1 (h ▸ List.mem_map_of_mem (f := fun c : context.Context => c.anchor.path) m)
    · intro d m n k seen
      obtain ⟨x, mx, same⟩ := List.mem_map.mp seen
      rcases from_ x mx with h | h
      · exact free' d (by simp [m]) n k (List.mem_map.mpr ⟨x, h, same⟩)
      · exact separate.1 d m x h n k same

/-! ## Messages -/

private theorem text_value {t : Str} (valid : Utf8Valid t.bytes.val) : Spelled 0 (quoted t.bytes.val) fun doc i => TextField doc (some i) (.Ok t) :=
  quoted_spelled valid

theorem query_spelled {q : context.Query} (ok : QuerySendable q) : Spelled 4 (queryText q) fun doc i => i = doc.root → QueryAt doc (.Ok q) := by
  have answer : ∀ floor, ContextWire.Floor (some floor) = q.floor → ContextWire.QueryAnswer q.service q.anchors q.maximum (some floor) (.Ok q) := fun floor same =>
    ⟨ok.named, ok.some_, ok.distinct, by rw [same]⟩
  have few : ∀ {doc : json.Document} {items : Slice Std.Usize}, Each (AnchorAt doc) items.val (.Ok q.anchors) → Few items.val (.Ok ()) := fun {doc items} h => by
    have := ListReads.count h
    rw [Few, ite_eq_left (by have := ok.few; omega)]
  cases floor : q.floor with
  | none =>
    rw [queryText, floor]
    refine (object_text (h := 3) (ready (bytes% "service") (by decide) (text_value ok.service) (by decide))
      [ready (bytes% "anchors") (by decide) (array_text (read := AnchorAt) q.anchors fun x m => anchor_text (ok.anchors x m)) (by decide),
        ready (bytes% "maxProfile") (by decide) (profile_text q.maximum) (by decide)] (by simp)).imp fun doc i ⟨pairs, at_, held⟩ here => ?_
    subst here
    obtain ⟨a, fa, service⟩ := field_held (camel := (bytes% "service").val) (snake := (bytes% "service").val) held rfl
    obtain ⟨b, fb, items, anchors, all⟩ := field_held (camel := (bytes% "anchors").val) (snake := (bytes% "anchors").val) held rfl
    obtain ⟨c, fc, v, maximum, is⟩ := field_held (camel := (bytes% "maxProfile").val) (snake := (bytes% "max_profile").val) held rfl
    exact .ok (a := pairs) at_ (.ok fa (.ok fb (.ok fc (.ok (field_missing held rfl) (.ok service (.ok (a := items) anchors (.ok (few all) (.ok (a := q.anchors) all
      (.ok (a := q.maximum) ⟨v, maximum, .inr is⟩ (.ok (a := Str.ofBytes []) rfl (answer _ (by rw [floor]; rfl))))))))))))
  | some f =>
    obtain ⟨full, valid⟩ := ok.floor f floor
    rw [queryText, floor, floorMember, ite_eq_right full]
    refine (object_text (h := 3) (ready (bytes% "service") (by decide) (text_value ok.service) (by decide))
      [ready (bytes% "anchors") (by decide) (array_text (read := AnchorAt) q.anchors fun x m => anchor_text (ok.anchors x m)) (by decide),
        ready (bytes% "maxProfile") (by decide) (profile_text q.maximum) (by decide),
        ready (bytes% "minSnapshotToken") (by decide) (text_value valid) (by decide)] (by simp)).imp fun doc i ⟨pairs, at_, held⟩ here => ?_
    subst here
    obtain ⟨a, fa, service⟩ := field_held (camel := (bytes% "service").val) (snake := (bytes% "service").val) held rfl
    obtain ⟨b, fb, items, anchors, all⟩ := field_held (camel := (bytes% "anchors").val) (snake := (bytes% "anchors").val) held rfl
    obtain ⟨c, fc, v, maximum, is⟩ := field_held (camel := (bytes% "maxProfile").val) (snake := (bytes% "max_profile").val) held rfl
    obtain ⟨d, fd, least⟩ := field_held (camel := (bytes% "minSnapshotToken").val) (snake := (bytes% "min_snapshot_token").val) held rfl
    exact .ok (a := pairs) at_ (.ok fa (.ok fb (.ok fc (.ok fd (.ok service (.ok (a := items) anchors (.ok (few all) (.ok (a := q.anchors) all
      (.ok (a := q.maximum) ⟨v, maximum, .inr is⟩ (.ok (a := f) least (answer _ (by rw [floor]; exact ite_eq_right full))))))))))))

/-- **A query written as ProtoJSON is the query read.** -/
theorem query_json_trip {q : context.Query} (ok : QuerySendable q) {out : Vec Std.U8}
    (sent : context.codec.Query.encode_protojson q = .ok out) (total : out.val.length ≤ 4194304) :
    context.codec.Query.decode_protojson out = .ok (.Ok q) := by
  have text := (query_json_encode q out).mp sent
  obtain ⟨doc, reads, means⟩ := (query_spelled ok).document (by decide) (text ▸ total)
  exact (query_json_exact out _).mpr (.inr ⟨total, .inl ⟨doc, text ▸ reads, means rfl⟩⟩)

theorem response_spelled {r : context.Response} (ok : ResponseSendable r) {t : Vec Std.U8} (ascii : ∀ b ∈ t.val, b.val < 128)
    (instant : InstantIs ⟨t⟩ r.stamp.expires) :
    Spelled 8 (responseText r t.val) fun doc i => i = doc.root → ResponseAt doc (.Ok {r with discarded := ⟨0, by decide⟩}) := by
  refine (object_text (h := 7) (ready (bytes% "service") (by decide) (text_value ok.service) (by decide))
    [ready (bytes% "descriptorEtag") (by decide) (text_value ok.etag) (by decide), ready (bytes% "subjectContextId") (by decide) (text_value ok.subject) (by decide),
      ready (bytes% "snapshotToken") (by decide) (text_value ok.token) (by decide),
      ready (bytes% "expireTime") (by decide) (quoted_spelled (t := ⟨t⟩) (.of_ascii ascii)) (by decide),
      ready (bytes% "profile") (by decide) (profile_text r.profile) (by decide),
      ready (bytes% "keySets") (by decide) (array_text (read := KeySetAt) r.key_sets fun x m => key_set_text (ok.sets x m)) (by decide),
      ready (bytes% "contexts") (by decide) (array_spelled r.contexts.val fun x m => context_text (ok.contexts x m)) (by decide)]
    (by simp)).imp fun doc i ⟨pairs, at_, held⟩ here => ?_
  subst here
  obtain ⟨a, fa, service⟩ := field_held (camel := (bytes% "service").val) (snake := (bytes% "service").val) held rfl
  obtain ⟨b, fb, etag⟩ := field_held (camel := (bytes% "descriptorEtag").val) (snake := (bytes% "descriptor_etag").val) held rfl
  obtain ⟨c, fc, subject⟩ := field_held (camel := (bytes% "subjectContextId").val) (snake := (bytes% "subject_context_id").val) held rfl
  obtain ⟨d, fd, token⟩ := field_held (camel := (bytes% "snapshotToken").val) (snake := (bytes% "snapshot_token").val) held rfl
  obtain ⟨e, fe, expires⟩ := field_held (camel := (bytes% "expireTime").val) (snake := (bytes% "expire_time").val) held rfl
  have expiry : ExpiryAt doc e (.Ok r.stamp.expires) := .ok (a := (⟨t⟩ : Str)) expires instant
  obtain ⟨f, ff, v, profile, is⟩ := field_held (camel := (bytes% "profile").val) (snake := (bytes% "profile").val) held rfl
  obtain ⟨g, fg, sets, listed, all⟩ := field_held (camel := (bytes% "keySets").val) (snake := (bytes% "key_sets").val) held rfl
  obtain ⟨h, fh, contexts, given, each⟩ := field_held (camel := (bytes% "contexts").val) (snake := (bytes% "contexts").val) held rfl
  exact .ok (a := pairs) at_ (.ok fa (.ok fb (.ok fc (.ok fd (.ok fe (.ok ff (.ok fg (.ok fh (.ok service (.ok etag (.ok subject (.ok token
    (.ok (a := r.stamp.expires) expiry (.ok (a := r.profile) ⟨v, profile, is⟩ (.ok (a := sets) listed (.ok (a := r.key_sets) all
      (.ok (a := ()) ok.table (.ok (a := contexts) given (.ok (a := (r.contexts, (⟨0, by decide⟩ : Std.Usize)))
        (contexts_text _ ok.apart ([], []) (by simp [Seen]) (by simp [Seen]) each) rfl)))))))))))))))))))

/-- **A response written as ProtoJSON is the response read**, with nothing dropped. -/
theorem response_json_trip {r : context.Response} (ok : ResponseSendable r) {out : Vec Std.U8}
    (sent : context.codec.Response.encode_protojson r = .ok out) (total : out.val.length ≤ 4194304) :
    context.codec.Response.decode_protojson out = .ok (.Ok {r with discarded := ⟨0, by decide⟩}) := by
  obtain ⟨t, made, text⟩ := (response_json_encode r out).mp sent
  obtain ⟨t', made', instant, ascii⟩ := format_total r.stamp.expires ok.expires
  cases made.symm.trans made'
  obtain ⟨doc, reads, means⟩ := (response_spelled ok ascii instant).document (by decide) (text ▸ total)
  exact (response_json_exact out _).mpr (.inr ⟨total, .inl ⟨doc, text ▸ reads, means rfl⟩⟩)

/-- Both encodings of one response are read as the same response. -/
theorem encodings_agree {r : context.Response} (ok : ResponseSendable r) {binary text : Vec Std.U8}
    (first : context.codec.Response.encode_protobuf r = .ok binary) (second : context.codec.Response.encode_protojson r = .ok text)
    (small : binary.val.length ≤ 4194304) (small' : text.val.length ≤ 4194304) :
    context.codec.Response.decode_protobuf binary = context.codec.Response.decode_protojson text :=
  (ContextWire.response_trip ok first small).trans (response_json_trip ok second small').symm

end AuthzProof.ContextJson

#print axioms AuthzProof.ContextJson.query_json_trip
#print axioms AuthzProof.ContextJson.response_json_trip
