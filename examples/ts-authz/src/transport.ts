// Queries and manifests over HTTP, as a browser application loads them.

import { fromJsonString, toJsonString } from "@bufbuild/protobuf";
import { MalformedReply, type Transport } from "./client.ts";
import {
  QueryPermissionContextsRequestSchema,
  QueryPermissionContextsResponseSchema,
} from "./gen/authz/v1/permission_context_pb.ts";
import { type Interpretation, interpretManifest } from "./interpretation.ts";

/** An answer that is not a success. With 401, the user has to sign in again. */
export class HttpError extends Error {
  override name = "HttpError";
  readonly status: number;

  constructor(what: string, status: number) {
    super(`${what}: HTTP ${status}`);
    this.status = status;
  }
}

/**
 * The permission service of an API that serves JSON over HTTP. The base is where
 * the `/v1` of the API begins, such as `https://library.example/api`.
 */
export function httpTransport(base: string | URL, init: () => RequestInit = () => ({})): Transport {
  const url = new URL(base);
  url.pathname = `${url.pathname.replace(/\/$/, "")}/v1:queryPermissionContexts`;
  url.search = url.hash = "";
  return async (request, signal) => {
    const options = init();
    const headers = new Headers(options.headers);
    headers.set("content-type", "application/json");
    const response = await fetch(url, {
      ...options,
      method: "POST",
      headers,
      body: toJsonString(QueryPermissionContextsRequestSchema, request),
      signal: options.signal ? AbortSignal.any([signal, options.signal]) : signal,
    });
    if (!response.ok) throw new HttpError("permission query", response.status);
    const text = await response.text();
    try {
      // A newer server can send members and claim kinds that are not known here.
      return fromJsonString(QueryPermissionContextsResponseSchema, text, { ignoreUnknownFields: true });
    } catch (error) {
      throw new MalformedReply("permission query", { cause: error });
    }
  };
}

/** What an API declares, from the manifest that its service has at a URL. */
export async function fetchManifest(
  url: string | URL,
  init: () => RequestInit = () => ({}),
): Promise<Interpretation> {
  const options = init();
  // The browser asks whether its copy is still the current one.
  const response = await fetch(url, { cache: "no-cache", ...options });
  if (!response.ok) throw new HttpError("manifest", response.status);
  return interpretManifest(await response.text());
}
