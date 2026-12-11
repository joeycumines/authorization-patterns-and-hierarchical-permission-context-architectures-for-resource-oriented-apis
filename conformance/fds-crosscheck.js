#!/usr/bin/env node
'use strict';

/*
 * Cross-checks for the raw FileDescriptorSet ingestion path:
 *   bytes -> conformance/fds-decode.js (independent decoder)
 *         -> MODEL.interpret (index.html)   [JS derivation]
 *         -> authz-oracle `descriptor` op   [Authz.Descriptor.valid]
 * The decoder shares no code with the model. Valid fixtures must be accepted by
 * both; Invalid fixtures must be rejected by both.
 */

const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const fs = require('node:fs');
const path = require('node:path');
const loadModel = require('../hack/load-model.js');
const { descriptorSet, descriptorSetBase64, interpretation, leanDescriptor, resolvedFeatures, descriptorRevision } = require('./fds-decode.js');

const root = path.resolve(__dirname);
const oracle = path.join(root, '..', 'formal', '.lake', 'build', 'bin', 'authz-oracle');
const { MODEL } = loadModel();

const fixtures = [
  { name: 'widgets.fds.bin', valid: true },
  { name: 'widgets-invalid.fds.bin', valid: false },
  { name: 'widgets-invalid-repeat.fds.bin', valid: false },
  { name: 'widgets-invalid-nodecl.fds.bin', valid: false },
  { name: 'widgets-invalid-wildcard.fds.bin', valid: false },
  { name: 'widgets-invalid-noplural.fds.bin', valid: false },
  { name: 'widgets-invalid-conflict.fds.bin', valid: false },
  { name: 'widgets-invalid-operation.fds.bin', valid: false },
  { name: 'widgets-invalid-wildcardvar.fds.bin', valid: false },
  { name: 'widgets-invalid-condition.fds.bin', valid: false },
  { name: 'widgets-invalid-response.fds.bin', valid: false },
  { name: 'widgets-invalid-collision.fds.bin', valid: false },
  { name: 'widgets-operations.fds.bin', valid: true },
  { name: 'widgets-invalid-itemfilter-standard.fds.bin', valid: false },
  { name: 'widgets-invalid-partial-singular.fds.bin', valid: false },
  { name: 'widgets-invalid-nose-effects-create.fds.bin', valid: false },
  { name: 'widgets-invalid-imported-noform.fds.bin', valid: false },
  { name: 'widgets-invalid-unimplemented-effect.fds.bin', valid: false },
  { name: 'widgets-operations-invalid.fds.bin', valid: false },
  // Interpretation-time rejection: the model refuses the method, and the Lean
  // descriptor has no representation of a rejected method (a non-required
  // service may leave it undeclared), so only the model verdict is asserted.
  { name: 'widgets-invalid-hoistmask.fds.bin', valid: false, lean: false },
  { name: 'widgets-invalid-tworepeated.fds.bin', valid: false },
  { name: 'widgets-invalid-peritemwild.fds.bin', valid: false },
  { name: 'widgets-invalid-allconditional.fds.bin', valid: false },
  { name: 'widgets-invalid-dupimported.fds.bin', valid: false },
  { name: 'widgets-invalid-parentroot.fds.bin', valid: false },
  { name: 'widgets-invalid-batchparent.fds.bin', valid: false },
  { name: 'widgets-invalid-singleton.fds.bin', valid: false },
  { name: 'widgets-invalid-badimport.fds.bin', valid: false },
  { name: 'widgets-invalid-parentchild.fds.bin', valid: false },
  { name: 'widgets-invalid-underivable.fds.bin', valid: false },
  { name: 'widgets-invalid-service.fds.bin', valid: false },
  { name: 'widgets-invalid-standard.fds.bin', valid: false },
  { name: 'widgets-invalid-multiform.fds.bin', valid: false },
  { name: 'widgets-invalid-streaming.fds.bin', valid: false },
  { name: 'widgets-invalid-restype.fds.bin', valid: false },
  { name: 'widgets-invalid-itemcond.fds.bin', valid: false },
  { name: 'widgets-invalid-importstandard.fds.bin', valid: false },
  // §4.2 build-rejection rows added as their own raw-FDS cases:
  // row 1 (api_service): malformed, underivable, contradicted by the resource prefix
  { name: 'widgets-invalid-service-malformed.fds.bin', valid: false },
  { name: 'widgets-invalid-service-noderive.fds.bin', valid: false },
  { name: 'widgets-invalid-service-contradicts.fds.bin', valid: false },
  // row 3: required service does not list an RPC of an implemented imported service
  { name: 'widgets-invalid-importmissing.fds.bin', valid: false },
  // row 4: unimplemented entry carrying authz
  { name: 'widgets-invalid-unimplemented-authz.fds.bin', valid: false },
  // row 5: no form, empty handler_policy (the unset value), REQUEST_SELECTED without its field
  { name: 'widgets-invalid-noform.fds.bin', valid: false },
  { name: 'widgets-invalid-emptyhandler.fds.bin', valid: false },
  { name: 'widgets-invalid-partial-noselector.fds.bin', valid: false },
  // row 6: a batch Get with items in both names[] and requests[].name
  { name: 'widgets-invalid-batchboth.fds.bin', valid: false },
  // row 7: requirements on a client-streaming RPC
  { name: 'widgets-invalid-clientstream-reqs.fds.bin', valid: false },
  // row 8: standard batch top-level parent without the items' child_type
  { name: 'widgets-invalid-batchparent-childtype.fds.bin', valid: false },
  // row 10: hoisted permission target has a different type on batch and child
  { name: 'widgets-invalid-hoist-type.fds.bin', valid: false },
  // row 12: target path ends at a message
  { name: 'widgets-invalid-target-message.fds.bin', valid: false },
  // row 14: plural equal to `service`; two types sharing one plural
  { name: 'widgets-invalid-plural-service.fds.bin', valid: false },
  { name: 'widgets-invalid-plural-collision.fds.bin', valid: false },
  // row 16: wildcard_variables on a custom non-READ requirement
  { name: 'widgets-invalid-wildcard-write.fds.bin', valid: false },
  // row 17: item_filter on a single-resource first requirement; filter not naming a READ
  { name: 'widgets-invalid-itemfilter-single.fds.bin', valid: false },
  { name: 'widgets-invalid-itemfilter-notread.fds.bin', valid: false },
  // row 21: explicit partial_success on a synchronous BatchGet
  { name: 'widgets-invalid-partial-syncbatch.fds.bin', valid: false },
  // row 23: condition not naming a bool field; per-item condition on a target not expanding it
  { name: 'widgets-invalid-condition-notbool.fds.bin', valid: false },
  { name: 'widgets-invalid-itemcondition.fds.bin', valid: false },
  // row 6: standard on a streaming RPC; row 21: partial results indexed by two repeated fields
  { name: 'widgets-invalid-standard-streaming.fds.bin', valid: false },
  { name: 'widgets-invalid-partial-twofields.fds.bin', valid: false },
  // Interpretation-time rejection like the hoisted update_mask: the model refuses the
  // method, and a non-required service may leave it undeclared in the Lean descriptor.
  { name: 'widgets-invalid-hoist-allowmissing.fds.bin', valid: false, lean: false },
  { name: 'widgets-renumbered.fds.bin', valid: true,
    numbers: { method: 60001, service: 60002, field: 60003 }, sameAs: 'widgets.fds.bin' },
  // Protobuf revision ruling: proto3 and released Editions are accepted; proto2 is rejected.
  { name: 'widgets-editions.fds.bin', valid: true },
  { name: 'widgets-proto3-optional.fds.bin', valid: true },
  { name: 'widgets-proto2.fds.bin', valid: false },
];

function decode(name, numbers) {
  const files = descriptorSet(fs.readFileSync(path.join(root, 'fixtures', name)));
  const decoded = interpretation(files, numbers);
  return { files, decoded, I: MODEL.interpret(decoded) };
}

function leanVerdict(files, I) {
  if (!fs.existsSync(oracle)) return null;
  const run = spawnSync(oracle, [], { input: JSON.stringify({ op: 'descriptor', descriptor: leanDescriptor(files, I) }) + '\n', encoding: 'utf8' });
  assert.equal(run.status, 0, run.stderr);
  return JSON.parse(run.stdout.trim()).ok;
}

for (const { name, valid, numbers, sameAs, lean: leanCheck = true } of fixtures) {
  const { files, I } = decode(name, numbers);
  const accepted = I.errors.length === 0;
  assert.equal(accepted, valid, `${name}: MODEL.interpret ${accepted ? 'accepted' : 'rejected'} a fixture expected to be ${valid ? 'accepted' : 'rejected'}: ${JSON.stringify(I.errors)}`);
  if (!leanCheck) { console.log(`${name}: MODEL.interpret rejects (Lean-side check not applicable).`); continue; }
  const lean = leanVerdict(files, I);
  if (lean === null) { console.log(`${name}: authz-oracle not built, JS-only check`); continue; }
  assert.equal(lean, valid, `${name}: Authz.Descriptor.valid returned ${lean}, expected ${valid}`);
  console.log(`${name}: MODEL.interpret and Authz.Descriptor.valid both ${valid ? 'accept' : 'reject'}.`);
  if (sameAs) {
    const reference = decode(sameAs).I;
    assert.equal(JSON.stringify(Object.keys(I.methods).sort()), JSON.stringify(Object.keys(reference.methods).sort()),
      `${name}: renumbered extension binding changed the method set`);
    assert.equal(JSON.stringify(Object.keys(I.keys).sort()), JSON.stringify(Object.keys(reference.keys).sort()),
      `${name}: renumbered extension binding changed the key set`);
    console.log(`${name}: adopter-renumbered extensions reproduce the reference interpretation.`);
  }
}

// Protobuf revision and Edition FeatureSet resolution: hierarchical file -> message -> field,
// synthetic oneofs distinguished from real ones, and proto2 evidence named.
const fileOf = (name, file) => resolvedFeatures(decode(name).files).find((f) => f.name === file);
const editions = fileOf('widgets-editions.fds.bin', 'widgets-editions.proto');
const widget = editions.messages.find((m) => m.name === 'Widget');
const field = (m, name) => m.fields.find((f) => f.name === name);
assert.equal(editions.syntax, 'editions', 'an edition file reports the editions revision');
assert.equal(editions.edition, 1000, 'Edition 2023 is carried through');
assert.equal(field(widget, 'name').presence, 1, 'Edition 2023 defaults singular fields to EXPLICIT presence');
assert.equal(field(widget, 'display_name').presence, 2, 'a field-level FeatureSet override resolves to IMPLICIT');
assert.equal(field(widget, 'display_name').features.utf8Validation, 3, 'a field-level UTF-8 override resolves to NONE');
assert.equal(editions.enums.find((e) => e.name === 'Openness').features.enumType, 2, 'an enum-level override resolves to CLOSED');
const optional = fileOf('widgets-proto3-optional.fds.bin', 'widgets-proto3-optional.proto')
  .messages.find((m) => m.name === 'GetWidgetRequest');
assert.deepEqual([field(optional, 'name').syntheticOneof, field(optional, 'name').realOneof, field(optional, 'name').presence],
  [true, false, 1], 'proto3_optional is a synthetic oneof with explicit presence, never a real arm');
const proto3 = fileOf('widgets.fds.bin', 'widgets.proto');
assert.equal(field(proto3.messages.find((m) => m.name === 'Widget'), 'name').presence, 2, 'proto3 singular fields default to IMPLICIT presence');
const proto2Revision = descriptorRevision(decode('widgets-proto2.fds.bin').files);
assert.equal(proto2Revision.syntax, 'proto2', 'the proto2 fixture is recognized as proto2');
assert.ok(proto2Revision.proto2Features.some((e) => e.startsWith('required field ')),
  'a required field is named as proto2-only evidence: ' + JSON.stringify(proto2Revision.proto2Features));
console.log('Edition FeatureSet inheritance, proto3_optional synthetic oneofs, and proto2 evidence resolved.');

// Shape assertions for the Valid fixture.
const { I } = decode('widgets.fds.bin');
assert.equal(I.apiService, 'widgets.example', 'service name derives from the shared resource prefix');
assert.deepEqual(Object.keys(I.methods).sort(), ['GetWidget', 'InspectWidget', 'ListWidgets']);
const key = (name) => I.keys[name];
assert.equal(key('widgets.get').cls, 'READ');
assert.equal(key('widgets.get').type, 'widgets.example/Widget');
assert.equal(key('widgets.list').cls, 'READ');
assert.equal(key('widgets.inspect').cls, 'READ');
assert.equal(key('widgets.inspect').type, 'widgets.example/Widget');
assert.equal(I.methods.GetWidget.effect, 'READ_ONLY');
assert.equal(I.methods.InspectWidget.effect, 'READ_ONLY');
const requirements = (name) => I.methods[name].requirements.map((r) => [r.key, r.cls, r.field, r.kind]);
assert.equal(JSON.stringify(requirements('GetWidget')), JSON.stringify([['widgets.get', 'READ', 'name', 'resource']]));
assert.equal(JSON.stringify(requirements('ListWidgets')), JSON.stringify([['widgets.list', 'READ', 'parent', 'parent']]));
assert.equal(JSON.stringify(requirements('InspectWidget')), JSON.stringify([['widgets.inspect', 'READ', 'name', 'resource']]));
// A deliberately corrupted decoder is caught: binding the service option number to
// the method extension silently yields no methods, which the shape assertions reject.
const corrupted = MODEL.interpret(interpretation(decode('widgets.fds.bin').files, { method: 51002 }));
assert.notEqual(Object.keys(corrupted.methods).length, 3,
  'a corrupted extension binding must not reproduce the valid interpretation');
// Corpus cases ship the descriptor set as base64; decoding it must reproduce the
// same interpretation as the raw bytes.
const raw = fs.readFileSync(path.join(root, 'fixtures', 'widgets.fds.bin'));
assert.equal(JSON.stringify(interpretation(descriptorSetBase64(raw.toString('base64')))),
  JSON.stringify(interpretation(descriptorSet(raw))), 'base64 and raw FDS disagree');
console.log('FDS cross-check passed (a corrupted extension binding is caught; base64 and raw payloads agree).');
