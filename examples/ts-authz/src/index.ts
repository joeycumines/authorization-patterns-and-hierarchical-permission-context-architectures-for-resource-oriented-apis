// What a user may do on an API whose methods are declared with the options in
// authz.v1 (§4.4). It reads what the API declares, loads what the user may do,
// and says for each call whether to offer it. The server decides again.

export type { Advice, Offer, OfferOptions, UsableMethod, Verdict } from "./advice.ts";
export type { Hint } from "./bind.ts";
export type { Ceiling, Unavailable } from "./ceiling.ts";
export {
  adviseOnce,
  Client,
  type Delivery,
  MalformedReply,
  type Mode,
  type Receipt,
  type Refusal,
  RejectedReply,
  systemTime,
  type Ticket,
  type Transport,
} from "./client.ts";
export { type DescriptorOptions, interpretDescriptors } from "./descriptors.ts";
export {
  Profile,
  type QueryPermissionContextsRequest,
  QueryPermissionContextsRequestSchema,
  type QueryPermissionContextsResponse,
  QueryPermissionContextsResponseSchema,
} from "./gen/authz/v1/permission_context_pb.ts";
export {
  type Interpretation,
  interpretManifest,
  type Method,
  type Permission,
  type Requirement,
} from "./interpretation.ts";
export { ManifestError } from "./manifest.ts";
export { Name } from "./name.ts";
export type { Pattern, Region } from "./pattern.ts";
export { type EncodedRequest, jsonRequest, messageRequest } from "./request.ts";
export { DescriptorError, Schema } from "./schema.ts";
export { PermissionStore, type StoreOptions } from "./store.ts";
export { fetchManifest, HttpError, httpTransport } from "./transport.ts";
