// Compare an interpretation manifest with what the reference model reads from
// the same descriptors, and with the message types in them.

import { bare } from './descriptors.mjs';

const KINDS = [undefined, 'DOUBLE', 'FLOAT', 'INT64', 'UINT64', 'INT32', 'FIXED64', 'FIXED32', 'BOOL', 'STRING', 'GROUP',
  'MESSAGE', 'BYTES', 'UINT32', 'ENUM', 'SFIXED32', 'SFIXED64', 'SINT32', 'SINT64'];
const REPEATED = 3;

const sorted = (list) => [...list].sort();
const by = (key) => (a, b) => (a[key] < b[key] ? -1 : 1);

function binding(r, resources) {
  const named = r.parentOf ? resources.find((one) => one.type === r.type).named : r.named;
  return {
    target: r.kind === 'root' ? { serviceRoot: true } : { [r.parentOf ? 'parentOf' : r.kind]: r.field },
    patterns: sorted(named),
    perItem: !!r.perItem,
    wildcardVariables: r.wildcardVariables ?? [],
  };
}

function method([rpc, m], resources) {
  const filter = m.itemFilter && m.requirements[0].key.replace(/\.[^.]+$/, '.') + m.itemFilter;
  return {
    rpc, disposition: m.disposition, handlerPolicy: m.handlerPolicy || undefined, effect: m.effect,
    requirements: m.requirements.map((r) => ({ key: r.key, binding: binding(r, resources), condition: r.condition || undefined })),
    itemFilter: filter || undefined,
  };
}

/** The same parts of what the manifest says, with patterns in the same order. */
const settled = (b) => ({ target: b.target, patterns: sorted(b.patterns), perItem: b.perItem, wildcardVariables: b.wildcardVariables });
const told = ({ rpc, disposition, handlerPolicy, effect, requirements, itemFilter }) => ({
  rpc, disposition, handlerPolicy, effect,
  requirements: requirements.map(({ key, binding: b, condition }) => ({ key, binding: settled(b), condition })), itemFilter,
});

/** The names and kinds of the fields of each message that a request can contain. */
function types(descriptors, inputs) {
  const out = new Map(), left = [...inputs];
  while (left.length) {
    const name = left.pop(), message = descriptors.messages.get(name);
    if (!message || out.has(name)) continue;
    const fields = message.record.records(2);
    out.set(name, fields.map((f) => `${f.string(1)} ${KINDS[f.number(5)]} ${bare(f.string(6))} ${f.number(4) === REPEATED}`));
    left.push(...fields.map((f) => bare(f.string(6))));
  }
  return out;
}

/** Where the two differ, or null. */
export function difference(model, descriptors, manifest) {
  const { methods, undeclared, resources } = model;
  const say = (what, mine, theirs) => {
    const [a, b] = [mine, theirs].map((part) => JSON.stringify(part));
    return a === b ? null : `${what}: ${a} and not ${b}`;
  };
  const known = Object.values(model.keys).map((k) => ({
    key: k.key, resourceType: k.type, operation: k.op, accessClass: k.cls, explicitGrantOnly: !!k.explicitOnly, patterns: sorted(new Set(k.named)),
  }));
  const local = [...undeclared].map((rpc) => ({ rpc, disposition: 'UNDECLARED', effect: 'UNKNOWN', requirements: [] }));
  const reached = types(descriptors, manifest.methods.map((m) => m.input));
  return say('version', 1, manifest.schemaVersion)
    ?? say('service', model.apiService || undefined, manifest.apiService)
    ?? say('resources', resources.filter((r) => r.plural).map((r) => ({ type: r.type, plural: r.plural, patterns: sorted(r.named) })).sort(by('type')),
      manifest.resources.map((r) => ({ ...r, patterns: sorted(r.patterns) })).sort(by('type')))
    ?? say('keys', known.sort(by('key')), manifest.keys.map((k) => ({ ...k, patterns: sorted(k.patterns) })).sort(by('key')))
    ?? say('methods', [...Object.entries(methods).map((m) => method(m, resources)), ...local].sort(by('rpc')), manifest.methods.map(told).sort(by('rpc')))
    ?? say('messages', sorted(reached.keys()), sorted(manifest.messages.map((m) => m.name)))
    ?? manifest.messages.map((m) => say(m.name, reached.get(m.name), m.fields.map((f) => `${f.name} ${f.kind} ${f.type ?? ''} ${f.repeated}`))).find(Boolean) ?? null;
}
