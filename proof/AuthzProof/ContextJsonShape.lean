module
public import AuthzProof.ContextJsonWriter

/-! §4.4. The ProtoJSON text of every message, and that the encoders append
    exactly that text, or return nothing when it exceeds a byte vector. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.ContextJson
open ContextProto (Adds Out bind_ok_iff extend_adds)

/-! ## The text -/

def member (key value : Bytes) : Bytes := (⟨34, by decide⟩ : Std.U8) :: (key ++ (⟨34, by decide⟩ : Std.U8) :: (⟨58, by decide⟩ : Std.U8) :: value)
def object (members : List (Bytes × Bytes)) : Bytes := (⟨123, by decide⟩ : Std.U8) :: (commas (members.map fun m => member m.1 m.2) ++ [⟨125, by decide⟩])
def array (items : List Bytes) : Bytes := (⟨91, by decide⟩ : Std.U8) :: (commas items ++ [⟨93, by decide⟩])

def scopeText : context.Scope → Bytes
  | .Root => object [((bytes% "serviceRoot").val, (bytes% "{}").val)]
  | .Resource n => object [((bytes% "resource").val, quoted n.path.bytes.val)]
  | .Collection n => object [((bytes% "collection").val, quoted n.path.bytes.val)]

def anchorText (n : name.Name) : Bytes := scopeText (if n.segments.val = [] then .Root else .Resource n)

def kindWord : context.Kind → Vec Std.U8
  | .Allow => bytes% "ALLOW"
  | .Deny => bytes% "DENY"
  | .Conditional => bytes% "CONDITIONAL"

def profileWord : context.Profile → Vec Std.U8
  | .GrantShaped => bytes% "PROFILE_GRANT_SHAPED"
  | .ScopedClaims => bytes% "PROFILE_SCOPED_CLAIMS"

def flagText (b : Bool) : Bytes := if b then (bytes% "true").val else (bytes% "false").val

def claimText (g : context.Group) : Bytes := object [
  ((bytes% "keySet").val, decimal g.key_set.val), ((bytes% "kind").val, quoted (kindWord g.kind).val),
  ((bytes% "scope").val, scopeText g.scope), ((bytes% "holes").val, array (g.holes.val.map scopeText))]

def contextText (c : context.Context) : Bytes := object [
  ((bytes% "anchor").val, anchorText c.anchor), ((bytes% "claims").val, array (c.claims.val.map claimText)),
  ((bytes% "descendantsOmitted").val, flagText c.descendants_omitted),
  ((bytes% "requestedAnchors").val, array (c.requested_anchors.val.map anchorText))]

def keySetText (s : context.KeySet) : Bytes := object [
  ((bytes% "id").val, decimal s.id.val), ((bytes% "keys").val, array (s.keys.val.map fun k => quoted k.bytes.val))]

/-- An empty minimum token is no minimum, so it is left out. -/
def floorMember : Option Str → List (Bytes × Bytes)
  | none => []
  | some f => if f.bytes.val = [] then [] else [((bytes% "minSnapshotToken").val, quoted f.bytes.val)]

def queryText (q : context.Query) : Bytes := object ([
  ((bytes% "service").val, quoted q.service.bytes.val), ((bytes% "anchors").val, array (q.anchors.val.map anchorText)),
  ((bytes% "maxProfile").val, quoted (profileWord q.maximum).val)] ++ floorMember q.floor)

def responseText (r : context.Response) (expires : Bytes) : Bytes := object [
  ((bytes% "service").val, quoted r.stamp.service.bytes.val), ((bytes% "descriptorEtag").val, quoted r.stamp.descriptor_etag.bytes.val),
  ((bytes% "subjectContextId").val, quoted r.stamp.subject.bytes.val), ((bytes% "snapshotToken").val, quoted r.stamp.token.bytes.val),
  ((bytes% "expireTime").val, quoted expires), ((bytes% "profile").val, quoted (profileWord r.profile).val),
  ((bytes% "keySets").val, array (r.key_sets.val.map keySetText)), ((bytes% "contexts").val, array (r.contexts.val.map contextText))]

/-! ## The writers -/

/-- One turn of a separated list, as every such loop is translated. -/
private theorem one_turn {α : Type} {spell : α → Bytes} {write : Out → α → Result Out} (wrote : ∀ x, Adds (fun out => write out x) (spell x))
    (i : Std.Usize) (x : α) : ∃ w, Adds w (spell x) ∧ ∀ out,
      (if i != (⟨0, by decide⟩ : Std.Usize) then (Vec.push out (⟨44, by decide⟩ : Std.U8) >>= fun o => write o x >>= fun p =>
          (i + (⟨1, by decide⟩ : Std.Usize)) >>= fun j => .ok (ControlFlow.cont (β := Out) (p, j)))
        else (.ok out >>= fun o => write o x >>= fun p => (i + (⟨1, by decide⟩ : Std.Usize)) >>= fun j => .ok (.cont (p, j)))) =
      ((if i != (⟨0, by decide⟩ : Std.Usize) then Vec.push out (⟨44, by decide⟩ : Std.U8) else .ok out) >>= fun o => w o >>= fun p =>
        (i + (⟨1, by decide⟩ : Std.Usize)) >>= fun j => .ok (.cont (p, j))) := by
  refine ⟨_, wrote x, fun out => ?_⟩
  split <;> rfl

theorem slice_adds {α : Type} {spell : α → Bytes} {write : Out → α → Result Out} (wrote : ∀ x, Adds (fun out => write out x) (spell x)) (xs : Slice α)
    {body : Out → Std.Usize → Result (ControlFlow (Out × Std.Usize) Out)}
    (form : ∀ out i, body out i = if i < Slice.len xs then
        (if i != (⟨0, by decide⟩ : Std.Usize) then (Vec.push out (⟨44, by decide⟩ : Std.U8) >>= fun o => Slice.index_usize xs i >>= fun x => write o x >>= fun p =>
            (i + (⟨1, by decide⟩ : Std.Usize)) >>= fun j => .ok (ControlFlow.cont (β := Out) (p, j)))
          else (.ok out >>= fun o => Slice.index_usize xs i >>= fun x => write o x >>= fun p => (i + (⟨1, by decide⟩ : Std.Usize)) >>= fun j => .ok (.cont (p, j))))
      else .ok (.done out)) :
    Adds (fun out => loop (fun s : Out × Std.Usize => body s.1 s.2) (out, ⟨0, by decide⟩)) (commas (xs.val.map spell)) := by
  refine commas_adds xs.val xs.bound (fun out i past => ?_) (fun i x at_ => ?_)
  · have stop : ¬ i < Slice.len xs := by change ¬ i.val < (Slice.len xs).val; rw [Slice.len_val]; omega
    simp only [form, stop, ↓reduceIte]
  · obtain ⟨w, adds, turn⟩ := one_turn wrote i x
    refine ⟨w, adds, fun out => ?_⟩
    obtain ⟨inside, read⟩ := List.getElem?_eq_some_iff.mp at_
    have go : i < Slice.len xs := by change i.val < (Slice.len xs).val; rw [Slice.len_val]; exact inside
    simp only [form, go, ↓reduceIte, Slice.index_usize_of_lt _ _ inside, read, bind_ok] at turn ⊢
    exact turn out

private theorem path_adds {n : name.Name} : Adds (fun out => do
    let s1 ← name.Name.as_str n
    let s2 ← core.str.Str.as_bytes s1
    json.push_json_string out s2) (quoted n.path.bytes.val) := quoted_adds n.path.bytes

theorem scope_adds (s : context.Scope) : Adds (fun out => context.codec.emit_scope out s) (scopeText s) := by
  cases s with
  | Root =>
    refine Adds.congr (Adds.spelled ((push_adds ⟨123, by decide⟩).seq ((extend_adds ((bytes% "\"serviceRoot\":{}") : Vec Std.U8)).seq (push_adds ⟨125, by decide⟩))) rfl) fun out => ?_
    rfl
  | Resource n =>
    refine Adds.congr (Adds.spelled ((push_adds ⟨123, by decide⟩).seq ((extend_adds ((bytes% "\"resource\":") : Vec Std.U8)).seq ((path_adds (n := n)).seq (push_adds ⟨125, by decide⟩)))) ?_) fun out => ?_
    · simp only [scopeText, object, member, List.map, commas, behind, List.flatMap_nil, List.append_nil]; rfl
    · simp only [context.codec.emit_scope, bind_assoc]; rfl
  | Collection n =>
    refine Adds.congr (Adds.spelled ((push_adds ⟨123, by decide⟩).seq ((extend_adds ((bytes% "\"collection\":") : Vec Std.U8)).seq ((path_adds (n := n)).seq (push_adds ⟨125, by decide⟩)))) ?_) fun out => ?_
    · simp only [scopeText, object, member, List.map, commas, behind, List.flatMap_nil, List.append_nil]; rfl
    · simp only [context.codec.emit_scope, bind_assoc]; rfl

theorem anchor_adds (n : name.Name) : Adds (fun out => context.codec.emit_anchor out n) (anchorText n) := by
  unfold anchorText
  by_cases root : n.segments.val = []
  · have is : name.Name.is_root n = .ok true := by simp [name.Name.is_root, alloc.vec.Vec.is_empty, root]
    rw [ite_eq_left root]
    refine Adds.congr (Adds.spelled ((push_adds ⟨123, by decide⟩).seq (extend_adds ((bytes% "\"serviceRoot\":{}}") : Vec Std.U8))) rfl) fun out => ?_
    simp only [context.codec.emit_anchor, is, bind_ok, ↓reduceIte, lift]; rfl
  · have is : name.Name.is_root n = .ok false := by simp [name.Name.is_root, alloc.vec.Vec.is_empty, root]
    rw [ite_eq_right root]
    refine Adds.congr (scope_adds (.Resource n)) fun out => ?_
    simp only [context.codec.emit_anchor, context.codec.emit_scope, is, bind_ok, Bool.false_eq_true, ↓reduceIte]

private theorem array_adds {f : Out → Result Out} {items : List Bytes} (h : Adds f (commas items)) :
    Adds (fun out => Vec.push out (⟨91, by decide⟩ : Std.U8) >>= fun o => f o >>= fun p => Vec.push p (⟨93, by decide⟩ : Std.U8)) (array items) :=
  (push_adds ⟨91, by decide⟩).seq (h.seq (push_adds ⟨93, by decide⟩))

theorem anchors_adds (xs : Slice name.Name) : Adds (fun out => context.codec.emit_anchor_array out xs) (array (xs.val.map anchorText)) :=
  array_adds (slice_adds (body := context.codec.emit_anchor_array_loop.body xs) anchor_adds xs fun out i => by
    simp only [context.codec.emit_anchor_array_loop.body])

theorem scopes_adds (xs : Slice context.Scope) : Adds (fun out => context.codec.emit_scope_array out xs) (array (xs.val.map scopeText)) :=
  array_adds (slice_adds (body := context.codec.emit_scope_array_loop.body xs) scope_adds xs fun out i => by
    simp only [context.codec.emit_scope_array_loop.body])

theorem kind_adds (k : context.Kind) : Adds (fun out => do
    let s ← context.codec.emit_kind k
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s) (quoted (kindWord k).val) := by
  cases k
  · exact Adds.spelled (extend_adds (bytes% "\"ALLOW\"" : Vec Std.U8)) (by decide)
  · exact Adds.spelled (extend_adds (bytes% "\"DENY\"" : Vec Std.U8)) (by decide)
  · exact Adds.spelled (extend_adds (bytes% "\"CONDITIONAL\"" : Vec Std.U8)) (by decide)

theorem profile_adds (p : context.Profile) : Adds (fun out => do
    let s ← context.codec.profile_literal p
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s) (quoted (profileWord p).val) := by
  cases p
  · exact Adds.spelled (extend_adds (bytes% "\"PROFILE_GRANT_SHAPED\"" : Vec Std.U8)) (by decide)
  · exact Adds.spelled (extend_adds (bytes% "\"PROFILE_SCOPED_CLAIMS\"" : Vec Std.U8)) (by decide)

theorem claim_adds (g : context.Group) : Adds (fun out => context.codec.emit_claim out g) (claimText g) := by
  refine Adds.congr (Adds.spelled ((extend_adds (bytes% "{\"keySet\":" : Vec Std.U8)).seq ((decimal_adds g.key_set).seq
    ((extend_adds (bytes% ",\"kind\":" : Vec Std.U8)).seq ((kind_adds g.kind).seq ((extend_adds (bytes% ",\"scope\":" : Vec Std.U8)).seq
      ((scope_adds g.scope).seq ((extend_adds (bytes% ",\"holes\":" : Vec Std.U8)).seq ((scopes_adds g.holes).seq (push_adds ⟨125, by decide⟩))))))))) ?_) fun out => ?_
  · simp only [claimText, object, member, List.map_cons, List.map_nil, commas, behind, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.append_assoc]; rfl
  · simp only [context.codec.emit_claim, bind_assoc]; rfl

theorem flag_adds (b : Bool) : Adds (fun out => alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out
    (if b then (bytes% "true" : Vec Std.U8) else (bytes% "false" : Vec Std.U8))) (flagText b) := by
  cases b
  · exact extend_adds (bytes% "false" : Vec Std.U8)
  · exact extend_adds (bytes% "true" : Vec Std.U8)

theorem context_adds (c : context.Context) : Adds (fun out => context.codec.emit_context out c) (contextText c) := by
  have claims : Adds (fun out => context.codec.emit_context_loop out c.claims ⟨0, by decide⟩) (commas (c.claims.val.map claimText)) :=
    slice_adds (body := context.codec.emit_context_loop.body c.claims) claim_adds c.claims fun out i => by
      simp only [context.codec.emit_context_loop.body, alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]; rfl
  refine Adds.congr (Adds.spelled ((extend_adds (bytes% "{\"anchor\":" : Vec Std.U8)).seq ((anchor_adds c.anchor).seq
    ((extend_adds (bytes% ",\"claims\":[" : Vec Std.U8)).seq (claims.seq ((extend_adds (bytes% "],\"descendantsOmitted\":" : Vec Std.U8)).seq
      ((flag_adds c.descendants_omitted).seq ((extend_adds (bytes% ",\"requestedAnchors\":" : Vec Std.U8)).seq
        ((anchors_adds c.requested_anchors).seq (push_adds ⟨125, by decide⟩))))))))) ?_) fun out => ?_
  · simp only [contextText, object, member, array, List.map_cons, List.map_nil, commas, behind, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.append_assoc]; rfl
  · cases h : c.descendants_omitted <;> simp only [context.codec.emit_context, h, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem key_set_adds (s : context.KeySet) : Adds (fun out => context.codec.emit_key_set out s) (keySetText s) := by
  have keys : Adds (fun out => context.codec.emit_key_set_loop out s.keys ⟨0, by decide⟩) (commas (s.keys.val.map fun k => quoted k.bytes.val)) :=
    slice_adds (body := context.codec.emit_key_set_loop.body s.keys) (write := fun out (k : Str) => json.push_json_string out k.bytes)
      (fun k => quoted_adds k.bytes) s.keys fun out i => by
      simp only [context.codec.emit_key_set_loop.body, alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]; rfl
  refine Adds.congr (Adds.spelled ((extend_adds (bytes% "{\"id\":" : Vec Std.U8)).seq ((decimal_adds s.id).seq
    ((extend_adds (bytes% ",\"keys\":[" : Vec Std.U8)).seq (keys.seq (extend_adds (bytes% "]}" : Vec Std.U8)))))) ?_) fun out => ?_
  · simp only [keySetText, object, member, array, List.map_cons, List.map_nil, commas, behind, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.append_assoc]; rfl
  · simp only [context.codec.emit_key_set]; rfl

theorem floor_adds (f : Option Str) : Adds (fun out => match f with
    | none => .ok out
    | some floor => do
      let b ← alloc.string.String.is_empty floor
      if b then .ok out
      else do
        let o ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out (bytes% ",\"minSnapshotToken\":" : Vec Std.U8)
        let s ← alloc.string.String.as_bytes floor
        json.push_json_string o s) (behind ((floorMember f).map fun m => member m.1 m.2)) := by
  cases f with
  | none => exact Adds.none
  | some f =>
    unfold floorMember
    by_cases empty : f.bytes.val = []
    · have is : alloc.string.String.is_empty f = .ok true := by simp [alloc.string.String.is_empty, core.str.Str.is_empty, alloc.vec.Vec.is_empty, empty]
      simp only [is, empty, bind_ok, ↓reduceIte]; exact Adds.none
    · have is : alloc.string.String.is_empty f = .ok false := by simp [alloc.string.String.is_empty, core.str.Str.is_empty, alloc.vec.Vec.is_empty, empty]
      simp only [is, empty, bind_ok, Bool.false_eq_true, ↓reduceIte]
      refine Adds.spelled ((extend_adds (bytes% ",\"minSnapshotToken\":" : Vec Std.U8)).seq (quoted_adds f.bytes)) ?_
      simp only [member, List.map_cons, List.map_nil, behind, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl

private theorem same_step {α β : Type} {x y : Result α} {f g : α → Result β} (first : x = y) (rest : ∀ a, f a = g a) : (x >>= f) = (y >>= g) := by
  rw [first, funext rest]

/-- §4.4. `encode_protojson` of a query returns exactly its one text, or
    nothing when that exceeds a byte vector. -/
theorem query_json_encode (q : context.Query) (out : Out) :
    context.codec.Query.encode_protojson q = .ok out ↔ out.val = queryText q := by
  have whole := (extend_adds (bytes% "{\"service\":" : Vec Std.U8)).seq ((quoted_adds q.service.bytes).seq
    ((extend_adds (bytes% ",\"anchors\":" : Vec Std.U8)).seq ((anchors_adds q.anchors).seq
      ((extend_adds (bytes% ",\"maxProfile\":" : Vec Std.U8)).seq ((profile_adds q.maximum).seq ((floor_adds q.floor).seq (push_adds ⟨125, by decide⟩)))))))
  have text := Adds.spelled whole (b := queryText q) (by
    simp only [queryText, object, member, List.map_cons, List.cons_append, List.nil_append, commas, behind, List.flatMap_cons, List.append_assoc]; rfl)
  rw [show queryText q = (Vec.new Std.U8).val ++ queryText q from rfl, ← text (Vec.new Std.U8) out]
  cases h : q.floor with
  | none => simp only [context.codec.Query.encode_protojson, h, bind_assoc]; rfl
  | some f =>
    obtain ⟨b, e⟩ : ∃ b, alloc.string.String.is_empty f = .ok b := ⟨_, rfl⟩
    cases b <;> (simp only [context.codec.Query.encode_protojson, h, e, bind_ok, bind_assoc, Bool.false_eq_true, ↓reduceIte]; rfl)

theorem sets_adds (r : context.Response) : Adds (fun out => context.codec.emit_key_sets_loop out r.key_sets ⟨0, by decide⟩) (commas (r.key_sets.val.map keySetText)) :=
  slice_adds (body := context.codec.emit_key_sets_loop.body r.key_sets) key_set_adds r.key_sets fun out i => by
    simp only [context.codec.emit_key_sets_loop.body]

theorem contexts_adds (r : context.Response) : Adds (fun out => context.codec.emit_contexts_loop out r.contexts ⟨0, by decide⟩) (commas (r.contexts.val.map contextText)) :=
  slice_adds (body := context.codec.emit_contexts_loop.body r.contexts) context_adds r.contexts fun out i => by
    simp only [context.codec.emit_contexts_loop.body]

/-- The response's encoder from the first field to the expiry, and from there to the end. -/
def stampWriter (r : context.Response) (out : Out) : Result Out := do
  let o ← Vec.push out (⟨123, by decide⟩ : Std.U8)
  let o ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o (bytes% "\"service\":" : Vec Std.U8)
  let o ← json.push_json_string o r.stamp.service.bytes
  let o ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o (bytes% ",\"descriptorEtag\":" : Vec Std.U8)
  let o ← json.push_json_string o r.stamp.descriptor_etag.bytes
  let o ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o (bytes% ",\"subjectContextId\":" : Vec Std.U8)
  let o ← json.push_json_string o r.stamp.subject.bytes
  let o ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o (bytes% ",\"snapshotToken\":" : Vec Std.U8)
  let o ← json.push_json_string o r.stamp.token.bytes
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o (bytes% ",\"expireTime\":" : Vec Std.U8)

def restWriter (r : context.Response) (t : Vec Std.U8) (out : Out) : Result Out := do
  let o ← json.push_json_string out t
  let o ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o (bytes% ",\"profile\":" : Vec Std.U8)
  let o ← (do let s ← context.codec.profile_literal r.profile
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o s)
  let o ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o (bytes% ",\"keySets\":[" : Vec Std.U8)
  let o ← context.codec.emit_key_sets_loop o r.key_sets ⟨0, by decide⟩
  let o ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o (bytes% "],\"contexts\":[" : Vec Std.U8)
  let o ← context.codec.emit_contexts_loop o r.contexts ⟨0, by decide⟩
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o (bytes% "]}" : Vec Std.U8)

def stampText (r : context.Response) : Bytes := (⟨123, by decide⟩ : Std.U8) :: (commas (List.map (fun m => member m.1 m.2) [
  ((bytes% "service").val, quoted r.stamp.service.bytes.val), ((bytes% "descriptorEtag").val, quoted r.stamp.descriptor_etag.bytes.val),
  ((bytes% "subjectContextId").val, quoted r.stamp.subject.bytes.val), ((bytes% "snapshotToken").val, quoted r.stamp.token.bytes.val)]) ++ (bytes% ",\"expireTime\":").val)

def restText (r : context.Response) (expires : Bytes) : Bytes := quoted expires ++ (behind (List.map (fun m => member m.1 m.2) [
  ((bytes% "profile").val, quoted (profileWord r.profile).val), ((bytes% "keySets").val, array (r.key_sets.val.map keySetText)),
  ((bytes% "contexts").val, array (r.contexts.val.map contextText))]) ++ [⟨125, by decide⟩])

theorem stamp_adds (r : context.Response) : Adds (stampWriter r) (stampText r) :=
  Adds.spelled ((push_adds ⟨123, by decide⟩).seq ((extend_adds (bytes% "\"service\":" : Vec Std.U8)).seq ((quoted_adds r.stamp.service.bytes).seq
    ((extend_adds (bytes% ",\"descriptorEtag\":" : Vec Std.U8)).seq ((quoted_adds r.stamp.descriptor_etag.bytes).seq
    ((extend_adds (bytes% ",\"subjectContextId\":" : Vec Std.U8)).seq ((quoted_adds r.stamp.subject.bytes).seq
    ((extend_adds (bytes% ",\"snapshotToken\":" : Vec Std.U8)).seq ((quoted_adds r.stamp.token.bytes).seq
    (extend_adds (bytes% ",\"expireTime\":" : Vec Std.U8)))))))))))
    (by simp only [stampText, member, List.map_cons, List.map_nil, List.cons_append, commas, behind, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]; rfl)

theorem rest_adds (r : context.Response) (t : Vec Std.U8) : Adds (restWriter r t) (restText r t.val) :=
  Adds.spelled ((quoted_adds t).seq ((extend_adds (bytes% ",\"profile\":" : Vec Std.U8)).seq ((profile_adds r.profile).seq
    ((extend_adds (bytes% ",\"keySets\":[" : Vec Std.U8)).seq ((sets_adds r).seq
    ((extend_adds (bytes% "],\"contexts\":[" : Vec Std.U8)).seq ((contexts_adds r).seq (extend_adds (bytes% "]}" : Vec Std.U8)))))))))
    (by simp only [restText, member, array, List.map_cons, List.map_nil, List.cons_append, behind, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]; rfl)

theorem response_split (r : context.Response) (t : Bytes) : responseText r t = stampText r ++ restText r t := by
  simp only [responseText, stampText, restText, object, member, List.map_cons, List.map_nil, List.cons_append, commas, behind, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc]
  rfl

private theorem lift_step {α β : Type} (x : α) (k : α → Result β) : (lift x >>= k) = k x := by simp [lift]
private theorem string_step {β : Type} (t : Str) (k : Slice Std.U8 → Result β) : (alloc.string.String.as_bytes t >>= k) = k t.bytes := by
  simp [alloc.string.String.as_bytes]
private theorem sets_step {β : Type} (out : Out) (xs : Slice context.KeySet) (k : Out → Result β) : (context.codec.emit_key_sets out xs >>= k) =
    (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out (bytes% ",\"keySets\":[" : Vec Std.U8) >>= fun o =>
      context.codec.emit_key_sets_loop o xs ⟨0, by decide⟩ >>= k) := by
  rw [← bind_assoc]; rfl
private theorem contexts_step (out : Out) (xs : Slice context.Context) : context.codec.emit_contexts out xs =
    (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out (bytes% "],\"contexts\":[" : Vec Std.U8) >>= fun o =>
      context.codec.emit_contexts_loop o xs ⟨0, by decide⟩ >>= fun o =>
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o (bytes% "]}" : Vec Std.U8)) := by
  unfold context.codec.emit_contexts; rw [lift_step]; refine same_step rfl fun _ => same_step rfl fun _ => ?_; rw [lift_step]; rfl

theorem response_runs (r : context.Response) : context.codec.Response.encode_protojson r =
    (stampWriter r (Vec.new Std.U8) >>= fun o => context.codec.format_ts r.stamp.expires >>= fun t => restWriter r t o) := by
  unfold context.codec.Response.encode_protojson stampWriter restWriter
  simp only [lift_step, string_step, sets_step, contexts_step, bind_assoc]
  repeat refine same_step rfl fun _ => ?_
  rfl

/-- §4.4. The same for a response, whose expiry is the text of an instant. -/
theorem response_json_encode (r : context.Response) (out : Out) :
    context.codec.Response.encode_protojson r = .ok out ↔
      ∃ t, context.codec.format_ts r.stamp.expires = .ok t ∧ out.val = responseText r t.val := by
  rw [response_runs, bind_ok_iff]
  constructor
  · rintro ⟨a, first, run⟩
    obtain ⟨t, made, last⟩ := bind_ok_iff.mp run
    refine ⟨t, made, ?_⟩
    rw [(rest_adds r t a out).mp last, (stamp_adds r _ a).mp first, response_split]; simp
  · rintro ⟨t, made, whole⟩
    rw [response_split] at whole
    have room : (stampText r).length < UScalarTy.Usize.size := by have := out.bound; rw [whole, List.length_append] at this; omega
    exact ⟨⟨stampText r, room⟩, (stamp_adds r _ _).mpr (by simp), bind_ok_iff.mpr ⟨t, made, (rest_adds r t _ out).mpr whole⟩⟩

end AuthzProof.ContextJson
