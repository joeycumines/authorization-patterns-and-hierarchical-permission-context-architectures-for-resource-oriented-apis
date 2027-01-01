import assert from "node:assert/strict";
import { createServer, type IncomingMessage, type ServerResponse } from "node:http";
import type { AddressInfo } from "node:net";
import { test, type TestContext } from "node:test";
import { fromJsonString, toJson } from "@bufbuild/protobuf";
import {
  QueryPermissionContextsRequestSchema,
  QueryPermissionContextsResponseSchema,
} from "../src/gen/authz/v1/permission_context_pb.ts";
import { Client, fetchManifest, HttpError, httpTransport, ManifestError } from "../src/index.ts";
import { about, api, fixture } from "./library.ts";

type Handler = (request: IncomingMessage, body: string, response: ServerResponse) => void;

/** A server on this machine for one test. */
async function serve(t: TestContext, handler: Handler): Promise<string> {
  const server = createServer(async (request, response) => {
    const chunks: Buffer[] = [];
    for await (const chunk of request) chunks.push(chunk);
    handler(request, Buffer.concat(chunks).toString(), response);
  });
  await new Promise<void>((resolve) => server.listen(0, "127.0.0.1", resolve));
  t.after(() => server.close());
  return `http://127.0.0.1:${(server.address() as AddressInfo).port}`;
}

test("queries the permission service over HTTP", async (t) => {
  const seen: IncomingMessage[] = [];
  const answers = [
    { status: 200, body: JSON.stringify({ ...toReply(), addedLater: true }) },
    { status: 503, body: "{}" },
    { status: 200, body: "<html>" },
  ];
  const base = await serve(t, (request, body, response) => {
    seen.push(request);
    const sent = fromJsonString(QueryPermissionContextsRequestSchema, body);
    assert.equal(sent.service, "library.example");
    const { status, body: answer } = answers.shift()!;
    response.writeHead(status, { "content-type": "application/json" }).end(answer);
  });
  const client = new Client(api);
  const send = httpTransport(base, () => ({ headers: { authorization: "Bearer ada" } }));
  const load = async () => (await client.load(send, undefined, undefined, () => 0n)).kind;
  assert.equal(await load(), "accepted");
  assert.equal(await load(), "unchanged");
  assert.equal(await load(), "rejected");
  assert.equal(seen[0]?.url, "/v1:queryPermissionContexts");
  assert.equal(seen[0]?.headers.authorization, "Bearer ada");
});

test("asks where the API is, and for as long as the application waits", async (t) => {
  const seen: string[] = [];
  const base = await serve(t, (request, _body, response) => {
    seen.push(request.url ?? "");
    if (seen.length <= 4) response.writeHead(404).end();
  });
  const ticket = new Client(api).dispatch();
  for (const path of ["", "/", "/library/api", "/library/api/"]) {
    await assert.rejects(httpTransport(base + path)(ticket.request, ticket.signal), HttpError);
  }
  const query = "/v1:queryPermissionContexts";
  assert.deepEqual(seen, [query, query, `/library/api${query}`, `/library/api${query}`]);
  const own = new AbortController();
  const late = httpTransport(base, () => ({ signal: own.signal }))(ticket.request, ticket.signal);
  own.abort(new Error("the page was left"));
  await assert.rejects(late, /the page was left/);
  const abandoned = httpTransport(base, () => ({ signal: new AbortController().signal }))(ticket.request, ticket.signal);
  ticket.abandon();
  await assert.rejects(abandoned, (error: Error) => error.name === "AbortError");
});

function toReply(): object {
  return toJson(QueryPermissionContextsResponseSchema, about("", ["books.get"])) as object;
}

test("loads the manifest of a service", async (t) => {
  const manifest = fixture("library.manifest.json").toString();
  const base = await serve(t, (request, _body, response) => {
    if (request.headers.cookie !== "session=ada") response.writeHead(401).end();
    else if (request.url === "/next") response.end(manifest.replace('"schemaVersion": 1', '"schemaVersion": 2'));
    else response.end(manifest);
  });
  const init = () => ({ headers: { cookie: "session=ada" } });
  const loaded = await fetchManifest(`${base}/manifest`, init);
  assert.equal(loaded.service, "library.example");
  assert.equal(loaded.etag, (JSON.parse(manifest) as { descriptorEtag: string }).descriptorEtag);
  await assert.rejects(fetchManifest(`${base}/next`, init), ManifestError);
  await assert.rejects(fetchManifest(`${base}/manifest`), (error) => error instanceof HttpError && error.status === 401);
});
