import Suite

/-! §4.1. The oneof discriminant for root is a present zero-length
message. The snapshot expires one nanosecond after the first second. -/
open Aeneas.Bounded authz Suite
namespace ContextWire
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 500000

def root : name.Name := ⟨t%"", ⟨[],by decide⟩⟩
def roots : Slice name.Name := ⟨[root],by decide⟩
def query : context.Query := ⟨t%"s",roots,.GrantShaped,some t%"t"⟩
def queryPB := b%"\x0a\x01s\x12\x02\x0a\x00\x18\x01\x22\x01t"
def queryJSON := b%"{\"service\":\"s\",\"anchors\":[{\"serviceRoot\":{}}],\"maxProfile\":\"PROFILE_GRANT_SHAPED\",\"minSnapshotToken\":\"t\"}"

def stamp : context.Stamp :=
  ⟨t%"s",t%"\"d\"",t%"a",t%"t",⟨⟨1,by decide⟩,⟨1,by decide⟩⟩⟩
def response : context.Response :=
  ⟨stamp,.GrantShaped,⟨[],by decide⟩,⟨[⟨root,roots,⟨[],by decide⟩,false⟩],by decide⟩,⟨0,by decide⟩⟩
def responsePB := b%"\x0a\x01s\x12\x03\"d\"\x1a\x01a\x22\x01t\x2a\x04\x08\x01\x10\x01\x30\x01\x42\x08\x0a\x02\x0a\x00\x22\x02\x0a\x00"
def responseJSON := b%"{\"service\":\"s\",\"descriptorEtag\":\"\\\"d\\\"\",\"subjectContextId\":\"a\",\"snapshotToken\":\"t\",\"expireTime\":\"1970-01-01T00:00:01.000000001Z\",\"profile\":\"PROFILE_GRANT_SHAPED\",\"keySets\":[],\"contexts\":[{\"anchor\":{\"serviceRoot\":{}},\"claims\":[],\"descendantsOmitted\":false,\"requestedAnchors\":[{\"serviceRoot\":{}}]}]}"

open context.codec
def requests :=
  (Query.encode_protobuf query, Query.encode_protojson query,
   Query.decode_protobuf queryPB, Query.decode_protojson queryJSON)
def replies :=
  (Response.encode_protobuf response, Response.encode_protojson response,
   Response.decode_protobuf responsePB, Response.decode_protojson responseJSON)
def refusals :=
  (Query.decode_protobuf b%"\x0a\x01s\x12\x02\x0a\x00\x12\x02\x0a\x00",
   Query.decode_protojson b%"{\"service\":\"s\",\"anchors\":[{\"serviceRoot\":{}}],\"maxProfile\":3}",
   Response.decode_protobuf b%"\x12\x05a", Response.decode_protojson b%"[")

kernel_reduction query_wire :
  requests = (.ok queryPB,.ok queryJSON,.ok (.Ok query),.ok (.Ok query))
kernel_reduction reply_wire :
  replies = (.ok responsePB,.ok responseJSON,.ok (.Ok response),.ok (.Ok response))
kernel_reduction rejected :
  refusals = (.ok (.Err .InvalidQuery),.ok (.Err .UnknownProfile),
    .ok (.Err .MalformedWire),.ok (.Err .MalformedWire))

#print axioms query_wire
#print axioms reply_wire
#print axioms rejected
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``requests,``replies,``refusals])
#reduce (implicits := true) requests
#reduce (implicits := true) replies
#reduce (implicits := true) refusals
end ContextWire
