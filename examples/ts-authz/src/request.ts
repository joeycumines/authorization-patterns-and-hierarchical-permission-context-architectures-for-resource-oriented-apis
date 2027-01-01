// The requests that an application asks about, as it is going to send them.

import { type DescMessage, type MessageShape, toBinary } from "@bufbuild/protobuf";

/** A request in the encoding in which it is sent. */
export type EncodedRequest =
  | { readonly encoding: "json"; readonly body: string }
  | { readonly encoding: "protobuf"; readonly type: DescMessage; readonly body: Uint8Array };

/**
 * A request of an application without generated code. It has the fields of the
 * RPC's request message, also those that go into the URL: `{ name: "books/1" }`.
 */
export function jsonRequest(fields: object): EncodedRequest {
  return { encoding: "json", body: JSON.stringify(fields) };
}

/** A message of generated code. */
export function messageRequest<Desc extends DescMessage>(type: Desc, message: MessageShape<Desc>): EncodedRequest {
  return { encoding: "protobuf", type, body: toBinary(type, message) };
}
