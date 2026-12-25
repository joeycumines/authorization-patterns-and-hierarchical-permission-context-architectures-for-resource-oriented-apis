import Suite

/-! §4.1 and §4.4. One Scoped Claims reply that uses every field, in both encodings. Then what a client may and may not
    read: a fault of the reply refuses all of it, and a fault inside one context drops that context alone. The bytes of
    the complete reply were written by `buf convert` from the JSON beside them and `proto/authz/v1`. -/
open Aeneas.Bounded authz Suite
namespace ReplyCheck
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000

def of {α : Type} (xs : List α) (small : xs.length < 1000 := by decide) : Slice α := ⟨xs,Nat.lt_trans small (by decide)⟩
def root : name.Name := ⟨t%"",of []⟩
def company : name.Name := ⟨t%"companies/A",of [t%"companies",t%"A"]⟩
def teams : name.Name := ⟨t%"companies/A/teams",of [t%"companies",t%"A",t%"teams"]⟩
def moment (s n : Nat) : freshness.Timestamp := ⟨UScalar.hcast .I64 (UScalar.wrap .U64 s),UScalar.wrap .U32 n⟩
def setOne : Std.I32 := ⟨1,by decide⟩
def setLast : Std.I32 := ⟨2147483647,by decide⟩

def complete : context.Response :=
  ⟨⟨t%"widgets.example",t%"\"tag\"",t%"alice/1",t%"t1",moment 1700000000 500000000⟩,.ScopedClaims,
    of [⟨setOne,of [t%"widgets.get",t%"widgets.list"]⟩,⟨setLast,of [t%"widgets.delete"]⟩],
    of [⟨root,of [root],of [⟨.Root,setOne,.Allow,of [.Collection teams,.Resource ⟨t%"companies/B",of [t%"companies",t%"B"]⟩]⟩],true⟩,
      ⟨company,of [company,⟨t%"companies/latest",of [t%"companies",t%"latest"]⟩],
        of [⟨.Collection teams,setOne,.Deny,of []⟩,⟨.Resource company,setLast,.Conditional,of []⟩],false⟩],⟨0,by decide⟩⟩
def raw (xs : List Nat) : List Std.U8 := xs.map (UScalar.wrap .U8)
def text (s : Slice Std.U8) : List Std.U8 := s.val
def completeProtobuf : Slice Std.U8 := of (
  raw [10,15] ++ text b%"widgets.example" ++ raw [18,5] ++ text b%"\"tag\"" ++ raw [26,7] ++ text b%"alice/1\"" ++
  raw [2,116,49,42,12,8,128,226,207,170,6,16,128,202,181,238,1,48,2,58,29,8,1,18,11] ++ text b%"widgets.get" ++ raw [18,12] ++
  text b%"widgets.list:" ++ raw [22,8,255,255,255,255,7,18,14] ++ text b%"widgets.deleteB8" ++
  raw [10,2,10,0,18,44,10,2,10,0,16,1,24,1,34,19,26,17] ++ text b%"companies/A/teams\"" ++ raw [13,18,11] ++
  text b%"companies/B" ++ raw [24,1,34,2,10,0,66,102,10,13,18,11] ++ text b%"companies/A" ++ raw [18,25,10,19,26,17] ++
  text b%"companies/A/teams" ++ raw [16,1,24,2,18,23,10,13,18,11] ++ text b%"companies/A" ++
  raw [16,255,255,255,255,7,24,3,34,13,18,11] ++ text b%"companies/A\"" ++ raw [18,18,16] ++ text b%"companies/latest")
def completeJson := b%"{\"service\":\"widgets.example\",\"descriptorEtag\":\"\\\"tag\\\"\",\"subjectContextId\":\"alice/1\",\"snapshotToken\":\"t1\",\"expireTime\":\"2023-11-14T22:13:20.5Z\",\"profile\":\"PROFILE_SCOPED_CLAIMS\",\"keySets\":[{\"id\":1,\"keys\":[\"widgets.get\",\"widgets.list\"]},{\"id\":2147483647,\"keys\":[\"widgets.delete\"]}],\"contexts\":[{\"anchor\":{\"serviceRoot\":{}},\"claims\":[{\"scope\":{\"serviceRoot\":{}},\"keySet\":1,\"kind\":\"ALLOW\",\"holes\":[{\"collection\":\"companies/A/teams\"},{\"resource\":\"companies/B\"}]}],\"descendantsOmitted\":true,\"requestedAnchors\":[{\"serviceRoot\":{}}]},{\"anchor\":{\"resource\":\"companies/A\"},\"claims\":[{\"scope\":{\"collection\":\"companies/A/teams\"},\"keySet\":1,\"kind\":\"DENY\"},{\"scope\":{\"resource\":\"companies/A\"},\"keySet\":2147483647,\"kind\":\"CONDITIONAL\"}],\"requestedAnchors\":[{\"resource\":\"companies/A\"},{\"resource\":\"companies/latest\"}]}]}"

open context.codec
kernel_reduction protobuf : (Response.encode_protobuf complete,Response.decode_protobuf completeProtobuf) = (.ok completeProtobuf,.ok (.Ok complete))
kernel_reduction protojson : (Response.decode_protojson completeJson,(do Response.decode_protojson (← Response.encode_protojson complete))) =
  (.ok (.Ok complete),.ok (.Ok complete))

/-! ## Spellings of one reply -/

def short : context.Response :=
  ⟨⟨t%"s",t%"d",t%"a",t%"t",moment 1 0⟩,.ScopedClaims,of [⟨⟨100,by decide⟩,of [t%"k"]⟩],
    of [⟨root,of [],of [⟨.Root,⟨100,by decide⟩,.Deny,of []⟩],false⟩],⟨0,by decide⟩⟩
kernel_reduction spellings : [
  b%"{\"service\":\"s\",\"descriptorEtag\":\"d\",\"subjectContextId\":\"a\",\"snapshotToken\":\"t\",\"expireTime\":\"1970-01-01T00:00:01Z\",\"profile\":2,\"keySets\":[{\"id\":100,\"keys\":[\"k\"]}],\"contexts\":[{\"anchor\":{\"serviceRoot\":{}},\"claims\":[{\"scope\":{\"serviceRoot\":{}},\"keySet\":100.0,\"kind\":2,\"holes\":[]}],\"requestedAnchors\":[],\"descendantsOmitted\":false}]}",
  b%"{\"contexts\":[{\"descendants_omitted\":null,\"requested_anchors\":null,\"claims\":[{\"holes\":null,\"kind\":\"CLAIM_KIND_DENY\",\"key_set\":\"1e2\",\"scope\":{\"resource\":null,\"service_root\":{}}}],\"anchor\":{\"service_root\":{}}}],\"key_sets\":[{\"keys\":[\"k\"],\"id\":\"100\"}],\"profile\":\"SCOPED_CLAIMS\",\"expire_time\":\"1970-01-01T01:00:01.000+01:00\",\"snapshot_token\":\"t\",\"subject_context_id\":\"a\",\"descriptor_etag\":\"d\",\"service\":\"s\"}"].mapM Response.decode_protojson =
  .ok [.Ok short,.Ok short]

/-! ## Faults -/

/-- How many contexts are kept and how many dropped, or why the reply is refused. -/
def outcome (reply : Result (core.result.Result context.Response context.ContextError)) : Result (core.result.Result (Nat × Nat) context.ContextError) := do
  match ← reply with | .Ok r => return .Ok (r.contexts.val.length,r.discarded.val) | .Err e => return .Err e
def join (parts : List (Slice Std.U8)) : Slice Std.U8 :=
  let bytes := (parts.map (·.val)).flatten
  if small : bytes.length < 1000 then of bytes small else of []
-- A reply about the root, with the text given at one place.
def withProfile (expires profile : Slice Std.U8) : Slice Std.U8 :=
  join [b%"{\"service\":\"s\",\"expireTime\":",expires,b%",\"profile\":",profile,b%"}"]
def withSets (sets : Slice Std.U8) : Slice Std.U8 :=
  join [b%"{\"service\":\"s\",\"expireTime\":\"1970-01-01T00:00:01Z\",\"profile\":2,\"keySets\":",sets,b%"}"]
def withContexts (contexts : Slice Std.U8) : Slice Std.U8 :=
  join [b%"{\"service\":\"s\",\"expireTime\":\"1970-01-01T00:00:01Z\",\"profile\":2,\"contexts\":[{\"anchor\":{\"serviceRoot\":{}}},",contexts,b%"]}"]
def outcomes (replies : List (Slice Std.U8)) := replies.mapM fun r => outcome (Response.decode_protojson r)

kernel_reduction envelopes : outcomes [
  withProfile b%"\"1970-01-01T00:00:01Z\"" b%"1",
  withProfile b%"\"1970-01-01T00:00:01Z\"" b%"0",withProfile b%"\"1970-01-01T00:00:01Z\"" b%"3",
  withProfile b%"\"1970-01-01T00:00:01Z\"" b%"null",withProfile b%"\"1970-01-01T00:00:01Z\"" b%"\"PROFILE_UNSPECIFIED\"",
  withProfile b%"null" b%"1",withProfile b%"1" b%"1",withProfile b%"\"1970-01-01t00:00:01Z\"" b%"1",withProfile b%"\"1970-01-01T00:00:01z\"" b%"1",
  withProfile b%"\"1970-01-01T00:00:01Z\"" b%"1,\"service\":\"s\"",b%"[]",b%"null"] =
  .ok (.Ok (0,0) :: (List.replicate 4 (.Err .UnknownProfile) ++ List.replicate 7 (.Err .MalformedWire)))

-- An identifier is a positive 32-bit integer, used once. The keys of a set are sorted and different.
kernel_reduction key_sets : outcomes [
  withSets b%"[{\"id\":2,\"keys\":[\"a\",\"b\"]},{\"id\":1}]",withSets b%"null",
  withSets b%"[{\"id\":0}]",withSets b%"[{\"id\":-1}]",withSets b%"[{\"id\":2147483648}]",withSets b%"[{\"id\":\"01\"}]",
  withSets b%"[{\"id\":\"+1\"}]",withSets b%"[{\"id\":\" 1\"}]",withSets b%"[{\"id\":1.5}]",withSets b%"[{\"keys\":[]}]",
  withSets b%"[{\"id\":1},{\"id\":\"1\"}]",withSets b%"[{\"id\":1,\"keys\":[\"b\",\"a\"]}]",withSets b%"[{\"id\":1,\"keys\":[\"a\",\"a\"]}]",
  withSets b%"[{\"id\":1,\"keys\":[null]}]",withSets b%"[null]",withSets b%"{}",withSets b%"[],\"key_sets\":[]"] =
  .ok (List.replicate 2 (.Ok (0,0)) ++ List.replicate 15 (.Err .MalformedWire))

-- The context of the root comes first and is kept.
kernel_reduction dropped : outcomes [
  withContexts b%"{}",withContexts b%"{\"anchor\":{}}",withContexts b%"{\"anchor\":{\"collection\":\"companies\"}}",
  withContexts b%"{\"anchor\":{\"resource\":\"companies//teams\"}}",withContexts b%"{\"anchor\":{\"resource\":\"a/1\"},\"requestedAnchors\":[{}]}",
  withContexts b%"{\"anchor\":{\"resource\":\"a/1\"},\"claims\":[{\"scope\":{\"resource\":\"a/1\"},\"keySet\":1}]}",
  withContexts b%"{\"anchor\":{\"resource\":\"a/1\"},\"claims\":[{\"scope\":{\"resource\":\"a/1\"},\"keySet\":1,\"kind\":0}]}",
  withContexts b%"{\"anchor\":{\"resource\":\"a/1\"},\"claims\":[{\"scope\":{\"resource\":\"a/1\"},\"keySet\":1,\"kind\":4}]}",
  withContexts b%"{\"anchor\":{\"resource\":\"a/1\"},\"claims\":[{\"scope\":{\"resource\":\"a/1\"},\"keySet\":1,\"kind\":\"MAYBE\"}]}",
  withContexts b%"{\"anchor\":{\"resource\":\"a/1\"},\"claims\":[{\"scope\":{},\"keySet\":1,\"kind\":1}]}",
  withContexts b%"{\"anchor\":{\"resource\":\"a/1\"},\"claims\":[{\"scope\":{\"resource\":\"a/1\"},\"keySet\":1,\"kind\":1,\"holes\":[{\"collection\":\"a/1/\"}]}]}"] =
  .ok (List.replicate 11 (.Ok (1,1)))

-- Two contexts may not share an anchor, nor a requested one, even when one of them is dropped.
kernel_reduction shared : outcomes [
  withContexts b%"{\"anchor\":{\"resource\":\"a/1\"},\"requestedAnchors\":[{\"resource\":\"a/x\"},{\"resource\":\"a/x\"}]}",
  withContexts b%"{\"anchor\":{\"serviceRoot\":{}}}",withContexts b%"{\"anchor\":{\"serviceRoot\":{}},\"claims\":[{\"keySet\":1}]}",
  withContexts b%"{\"anchor\":{\"resource\":\"a/1\"},\"requestedAnchors\":[{\"resource\":\"a/x\"}],\"claims\":[{\"keySet\":1}]},{\"anchor\":{\"resource\":\"a/2\"},\"requestedAnchors\":[{\"resource\":\"a/x\"}]}",
  withContexts b%"null"] = .ok (.Ok (2,0) :: List.replicate 4 (.Err .MalformedWire))

#print axioms protobuf
#print axioms protojson
#print axioms spellings
#print axioms envelopes
#print axioms key_sets
#print axioms dropped
#print axioms shared
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``outcomes,``Response.encode_protobuf,``Response.encode_protojson,``Response.decode_protobuf])
end ReplyCheck
