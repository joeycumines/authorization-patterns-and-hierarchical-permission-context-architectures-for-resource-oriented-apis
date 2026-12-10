#!/usr/bin/env node
'use strict';

/*
 * Reference adapter: the specification's own JS MODEL behind the line-JSON
 * protocol (conformance/oracle-v1.schema.json). One request per line in, one
 * ok-or-error record per line out. It proves the runner protocol end-to-end
 * against a second reference implementation; it is not a production surface.
 */

const loadModel = require('../../hack/load-model.js');
const { descriptorSet, interpretation } = require('../fds-decode.js');
const { MODEL } = loadModel();

const knowledge = (value) => (value === 'allow' ? 'ALLOW' : value === 'deny' ? 'DENY'
  : value === 'needsRow' ? 'INDETERMINATE' : value);
const flag = (value) => (value === true ? 'ALLOW' : 'DENY');
const profile = (value) => (value === 'scopedClaims' ? 'SCOPED_CLAIMS'
  : value === 'grantShaped' ? 'GRANT_SHAPED' : value);
const domain = (patterns) => patterns.map((p) => p.map((a) => (a.var ? '*' : a.lit.value)));

function handle(request) {
  switch (request.op) {
    case 'interpretFds': {
      // Raw FileDescriptorSet bytes enter here as base64. This adapter parses
      // them itself (fds-decode.js, an independent parser) before interpreting;
      // no normalized descriptor JSON crosses the protocol.
      const files = descriptorSet(Buffer.from(request.fdsBase64, 'base64'));
      const I = MODEL.interpret(interpretation(files));
      if (I.errors.length) throw new Error(I.errors.join('; '));
      return { apiService: I.apiService, methods: Object.keys(I.methods).sort(), keys: Object.keys(I.keys).sort() };
    }
    case 'segment': return MODEL.segmentOk(request.value);
    case 'read': return MODEL.readStatus({ exists: request.exists, target: knowledge(request.target),
      parentList: flag(request.parentList) });
    case 'create': return MODEL.createStatus({ authorized: request.authorized, nameTaken: request.taken,
      getExisting: flag(request.getExisting), listParent: flag(request.listParent) });
    case 'zeroMatch': {
      const q = request.query || {};
      return MODEL.zeroMatchStatus({ ...q, region: knowledge(q.region), regionList: knowledge(q.regionList),
        regionGet: knowledge(q.regionGet) });
    }
    case 'wildcardGet': {
      const q = request.query || {};
      return MODEL.wildcardGetStatus({ ...q, target: knowledge(q.target), regionList: knowledge(q.regionList),
        regionGet: knowledge(q.regionGet) });
    }
    case 'effectiveMask': {
      const fieldMap = Object.fromEntries((request.fields || []).map((f) => [f.path, f]));
      return MODEL.effectiveMask(request.request, fieldMap);
    }
    case 'contextValid': {
      const domains = Object.fromEntries(request.keys.map(([k, ps]) => [k, domain(ps)]));
      // The wire spells claim kinds in the enum encoding; the validator uses the model's.
      const context = { ...request.context,
        claims: (request.context.claims || []).map((c) => ({ ...c, kind: String(c.kind).toUpperCase() })) };
      return MODEL.validateContext(context, domains, profile(request.profile)) === null;
    }
    case 'minSnapshot': {
      const s = request.server;
      const server = { authority: s.revision.authority, epoch: s.revision.epoch, seq: s.revision.counter,
        ...(s.minKnownCounter ? { minKnownSeq: s.minKnownCounter } : {}) };
      const status = MODEL.serveWithMinSnapshot(server, request.floor);
      return ({ OK: 'ok', UNAVAILABLE: 'unavailable', INVALID_ARGUMENT: 'invalidArgument' })[status] ?? status;
    }
    case 'trace': {
      // Fold deliveries through the same client machine the oracle's trace op uses.
      const keys = Object.fromEntries((request.keys || []).map(([k, ps]) => [k, domain(ps)]));
      let state = { service: request.service, session: request.session };
      const actions = [];
      for (const e of request.events) {
        if (e.kind !== 'receive') { actions.push(e.kind.toLowerCase()); continue; }
        const ticket = e.ticket || {};
        const reply = e.protoJson ? MODEL.decodeProtoJsonResponse(e.reply, keys) : MODEL.decodeResponse(e.reply, keys);
        if (!reply || reply.error) { actions.push('discard'); continue; }
        const out = MODEL.acceptNextSnapshot(state, reply, ticket.minToken || '', {
          sentService: request.service, sessionId: ticket.session,
          sentMaxProfile: ticket.maxProfile || 'SCOPED_CLAIMS',
          sentResetGeneration: ticket.generation, now: e.now });
        actions.push(out.accepted ? out.action.toLowerCase() : 'discard');
        state = out.state;
      }
      const results = (request.queries || []).map((q) => MODEL.evaluate(state, keys, q.key, q.q, q.now, q.maximum || 'SCOPED_CLAIMS').result.toLowerCase());
      const scopes = (request.scopes || []).map((q) => {
        const evidence = MODEL.evaluateScope(state, keys, q.key, q.q, q.now, q.maximum || 'SCOPED_CLAIMS');
        return { result: evidence.result.toLowerCase(), token: evidence.token };
      });
      const listings = (request.listings || []).map((q) => MODEL.usableRegions(state, keys, q.key, q.now, q.maximum || 'SCOPED_CLAIMS')
        .map((r) => ({ path: r.claim.path, holes: r.claim.holes, token: r.token })));
      return { actions, results, scopes, listings };
    }
    default: throw new Error(`the JS MODEL adapter does not implement op '${request.op}'`);
  }
}

function answer(line) {
  if (!line.trim()) return;
  let record;
  try { record = { ok: handle(JSON.parse(line)) }; } catch (error) { record = { error: error.message }; }
  console.log(JSON.stringify(record));
}

let buffer = '';
process.stdin.setEncoding('utf8');
process.stdin.on('data', (chunk) => {
  buffer += chunk;
  const lines = buffer.split('\n');
  buffer = lines.pop();
  for (const line of lines) answer(line);
});
process.stdin.on('end', () => answer(buffer));
