// Judge traces with the reference model in index.html. Reads a trace, a call
// and then the crate's value on each line, and answers each value with
// `= value`. The answer holds `_` for each part that the model does not state,
// so a call it knows nothing of is answered `= _`.

import { readFileSync } from 'node:fs';
import { createInterface } from 'node:readline';
import { Descriptors, Uncovered } from './descriptors.mjs';
import { bindable, decode, plainMasks } from './requests.mjs';
import { ANY, con, none, parse, print, some, text, bytes } from './values.mjs';

const [indexPath, fixtures] = process.argv.slice(2);
const script = [...readFileSync(indexPath, 'utf8').matchAll(/<script>([\s\S]*?)<\/script>/g)].map((m) => m[1]).find((s) => s.includes('AuthzModel = '));
const host = { exports: {} };
new Function('module', script)(host);
const M = host.exports.MODEL;

const title = (word) => word[0].toUpperCase() + word.slice(1).toLowerCase();
const camel = (word) => word.split('_').map(title).join('');
const same = (a, b) => print(a) === print(b);
const ok = (value) => con('Ok', value), err = (value) => con('Err', value);

/** The model gives no order to these, so follow the crate's. */
function ordered(values, said, id = print) {
  const at = new Map((Array.isArray(said) ? said : []).map((value, i) => [id(value), i]));
  return [...values].sort((a, b) => (at.get(id(a)) ?? Infinity) - (at.get(id(b)) ?? Infinity));
}

const pattern = (name) => con('Pattern', name === '' ? [] : name.split('/').map((part) => (
  part.startsWith('{') ? con('Id', bytes(part.slice(1, -1))) : con('Literal', bytes(part)))));
const permission = ({ key, type, op, cls, explicitOnly }) => con('Permission', bytes(key), bytes(type), bytes(op), con(title(cls)), con(String(!!explicitOnly)));

/** A parent that a resource's name implies is bound by the patterns of that name. */
function binding(r, said, resources) {
  const named = r.parentOf ? resources.find((one) => one.type === r.type).named : r.named;
  const target = r.kind === 'root' ? con('Root') : con(r.parentOf ? 'ParentOf' : title(r.kind), bytes(r.field));
  return con('Binding', target, ordered(named.map(pattern), said?.args[1]), con(String(!!r.perItem)), (r.wildcardVariables ?? []).map((v) => bytes(v)));
}

const requirement = (r, said, resources) => con('Requirement', permission(r), binding(r, said?.args[1], resources), r.condition ? some(bytes(r.condition)) : none);

function method([name, m], said, resources) {
  const disposition = m.disposition === 'HANDLER_POLICY' ? con('HandlerPolicy', bytes(m.handlerPolicy)) : con(camel(m.disposition));
  const stated = said?.args[4], filter = m.itemFilter && m.requirements[0].key.replace(/\.[^.]+$/, '.') + m.itemFilter;
  return con('Method', bytes(name), ANY, disposition, con(camel(m.effect)), m.requirements.map((r, i) => requirement(r, stated?.[i], resources)),
    ANY, ANY, filter ? some(con('Permission', bytes(filter), ANY, ANY, con('Read'), ANY)) : none, ANY, ANY);
}

const effect = (m) => con(camel(m.effect));
const cls = (value) => value.con.toUpperCase();
const type = (value) => (value.con === 'Any' ? '*' : text(value.args[0]));
const selector = ({ args: [resource, action] }) => ({ type: type(resource), ...(action.con === 'Class' ? { cls: cls(action.args[0]) } : { op: text(action.args[0]) }) });
const ceiling = (value) => (value.con === 'Restricted' ? { ceiling: value.args[0].map(({ args }) => ({ type: type(args[0]), cls: cls(args[1]) })) } : {});
const path = (name) => name.args[1].map(text);
const time = (stamp) => Number(stamp.args[0]) * 1000 + Number(stamp.args[1]) / 1e6;

/** The model reads milliseconds. */
function clock(...stamps) {
  if (!stamps.every((s) => Number.isSafeInteger(time(s)) && time(s) >= 0)) throw new Uncovered('a time between milliseconds');
  return stamps.map(time);
}

/** The errors of a service that is described well but declared wrongly. The
 *  model has a rule for each. The rest are about the descriptors. */
const RULES = ['MissingService', 'InvalidServiceName', 'InvalidResource', 'InvalidPattern', 'ConflictingPatterns', 'ConflictingPlural', 'MissingDeclaration',
  'AmbiguousDeclaration', 'InvalidMethodShape', 'InvalidReference', 'InvalidWildcard', 'ConflictingPermission'];

let slots;
const catalogs = new Map();

function live(value) {
  const known = 'slot' in value ? slots.get(value.slot) : 'update' in value ? slots.get(value.update) : null;
  if (!known) throw new Uncovered('an object that the model did not make');
  return known;
}
const catalog = (value) => (value.con === 'client::Client::catalog' ? live(value.args[0]).known : live(value));
/** The crate may have changed these in ways that the model did not follow. */
function forget(args) {
  for (const arg of args) if ('update' in arg) slots.delete(arg.update);
  return ANY;
}
const remember = (said, made) => { if (said.con === 'Ok') slots.set(said.args[0].slot, made); };

function interpret([file, symbol], said, line) {
  let made = catalogs.get(line);
  if (!made) {
    const descriptors = new Descriptors(file);
    const api = descriptors.api(text(symbol));
    const model = api && M.interpret(api, { fieldGuards: true });
    for (const [name, m] of Object.entries(model?.methods ?? {})) {
      m.input = descriptors.input(name);
      m.resourceMessage = m.writerBinding && Object.keys(api.resources).find((r) => api.resources[r].type === m.writerBinding.type && descriptors.messages.has(r));
    }
    made = { descriptors, model };
    if (catalogs.size > 64) catalogs.clear();
    catalogs.set(line, made);
  }
  if (made.model && !made.model.errors.length) {
    if (said.con === 'Ok') { slots.set(said.args[0].slot, made); return ok(ANY); }
    return RULES.includes(said.args[0].con) ? ok(ANY) : ANY;
  }
  return err(ANY);
}

const VERDICT = { ALLOW: 'Allow', CONDITIONAL: 'Conditional', UNLOADED: 'Unloaded', DEFER: 'Defer' };
const verdict = (one) => (one.verdict === 'DENY' ? con(one.reason === 'CEILING' ? 'DenyCeiling' : 'DenyPolicy') : con(VERDICT[one.verdict]));

/** Whether the server refuses a batch as invalid once every permission is
 *  granted. A partial one reports each item alone, so leave out what does not bind. */
function invalid(model, rpc, request, items) {
  const kept = items ? Object.fromEntries(Object.entries(request).map(([path, value]) => (
    [path, path.includes('[]') ? value.filter((_, i) => items[i].verdict !== 'DEFER') : value]))) : request;
  const every = M.rulesFromGrants([{ scope: [], selectors: Object.values(model.keys).map(({ type, op }) => ({ type, op })) }], model.keys);
  return M.batchRequestStatus(every, model, rpc, kept) === 'INVALID_ARGUMENT';
}

function advice({ descriptors, model }, frames, now, call, limit, said) {
  const rpc = text(call.args[0]), options = { ...ceiling(limit), now };
  const available = M.methodAvailable(model, rpc, options);
  if (!available.available) return err(con(title(available.reason)));
  const m = model.methods[rpc];
  if (m?.disposition !== 'REQUIREMENTS') return ok(con('Atomic', con('Defer')));
  const body = decode(descriptors, m.input, call.args[1].con, call.args[2]), request = bindable(descriptors, m.input, m, body);
  const offer = M.offerDetailed(model, frames, model.domains, rpc, request, options);
  // An invalid request gives DEFER (§4.4). The model's offer does not look for
  // what makes a request invalid after it binds, but its batch status does.
  let refused;
  const judged = (one, told) => {
    if (one.con === 'DenyCeiling' || told?.con !== 'Defer') return one;
    refused ??= !plainMasks(descriptors, m, body) || ![request.id, ...(request['requests[].id'] ?? [])].every((id) => !id || M.segmentOk(id))
      || invalid(model, rpc, request, offer.partial && offer.items);
    return refused ? ANY : one;
  };
  const [told, items] = said.con === 'Ok' ? said.args[0].args : [];
  if (!offer.partial) return ok(con('Atomic', judged(verdict(offer), told)));
  return ok(con('Partial', verdict({ verdict: offer.operation, reason: offer.reason }), offer.items.map((one, i) => judged(verdict(one), items?.[i]))));
}

const anchor = (name) => (path(name).length ? { resource: path(name).join('/') } : { serviceRoot: {} });
const scope = (value) => (value.con === 'Root' ? { serviceRoot: {} } : { [value.con.toLowerCase()]: path(value.args[0]).join('/') });

function response(value) {
  const [stamp, profile, sets, contexts, unread] = value.args, [service, etag, subject, token, expires] = stamp.args;
  clock(expires);
  return {
    service: text(service), descriptorEtag: text(etag), subjectContextId: text(subject), snapshotToken: text(token),
    expireTime: new Date(time(expires)).toISOString(), profile: profile.con === 'GrantShaped' ? 'PROFILE_GRANT_SHAPED' : 'PROFILE_SCOPED_CLAIMS',
    keySets: sets.map(({ args: [id, keys] }) => ({ id: Number(id), keys: keys.map(text) })),
    contexts: [...contexts.map(({ args: [at, asked, claims, omitted] }) => ({
      anchor: anchor(at), requestedAnchors: asked.map(anchor), descendantsOmitted: omitted.con === 'true',
      claims: claims.map(({ args: [where, set, kind, holes] }) => ({ scope: scope(where), keySet: Number(set), kind: 'CLAIM_KIND_' + kind.con.toUpperCase(), holes: holes.map(scope) })),
    })), ...Array(Number(unread)).fill(null)],
  };
}

/** What one reply for the service root proves at a time. */
function root(value, reply, at) {
  const [now] = clock(at), known = catalog(value), { model } = known;
  const sent = M.rootSnapshotDispatch(M.rootSnapshotState(model.apiService, 's'));
  const { state } = M.acceptRootSnapshot(sent.state, sent.tag, response(reply), { domains: model.domains, now });
  return { known, frames: M.rootSnapshotFrames(state, { now }), now };
}

// A client that keeps one snapshot of the service root (§4.4).
function client([at, session, retention], said) {
  const known = catalog(at);
  if (!session.length) return err(con('EmptySession'));
  if (retention.con === 'Single') remember(said, { known, state: M.rootSnapshotState(known.model.apiService, text(session)) });
  return ANY;
}

function ask([at], said) {
  const one = live(at), { state, tag, request } = M.rootSnapshotDispatch(one.state);
  one.state = state;
  if (said.con === 'Ok') slots.set(said.args[0].args[1].slot, { tag });
  return ok(con('pair', con('Query', bytes(request.service), [con('Name', bytes(''), [])], con('GrantShaped'),
    request.minSnapshotToken === undefined ? none : some(bytes(request.minSnapshotToken))), ANY));
}

function hear([at, asked, reply, when], said) {
  const one = live(at), { tag } = live(asked);
  const [now] = clock(when);
  const heard = M.acceptRootSnapshot(one.state, tag, response(reply), { domains: one.known.model.domains, now });
  slots.set(at.update, { ...one, state: heard.state });
  if (heard.accepted) return con('Accepted', con(heard.refreshDescriptors ? 'RefreshDescriptors' : 'None'), ANY);
  if (heard.reason === 'SUPERSEDED') return con('Ignored');
  if (['Accepted', 'Ignored'].includes(said.con)) return con('Cleared', ANY);
  return ANY;
}

function adviser(value) {
  if (value.con === 'client::RootSnapshot::advice') { const [at, reply, , now] = value.args[0].args; return root(at, reply, now); }
  if (value.con !== 'client::Client::at') throw new Uncovered('another source of advice');
  const { known, state } = live(value.args[0]), [now] = clock(value.args[1]);
  return { known, frames: M.rootSnapshotFrames(state, { now }), now };
}

const CALLS = {
  'descriptor::Catalog::interpret': interpret,
  'descriptor::Catalog::api_service': ([at]) => { const name = catalog(at).model.apiService; return name ? some(bytes(name)) : none; },
  'descriptor::Catalog::resources': ([at], said) => ordered(catalog(at).model.resources.filter((r) => r.plural).map((r) => con('Resource', bytes(r.type), bytes(r.plural),
    ordered(r.named.map(pattern), said.find((s) => text(s.args[0]) === r.type)?.args[2]))), said),
  'descriptor::Catalog::keys': ([at], said) => {
    const id = (key) => print(key.args[0]), told = new Map(said.map((key) => [id(key), key]));
    return ordered(Object.values(catalog(at).model.keys).map((k) => {
      const key = con('Key', permission(k), []);
      key.args[1] = ordered([...new Set(k.named)].map(pattern), told.get(id(key))?.args[1]);
      return key;
    }), said, id);
  },
  'descriptor::Catalog::methods': ([at], said) => {
    const id = (m) => text(m.args[0]), told = new Map(said.map((m) => [id(m), m]));
    const { methods, undeclared, resources } = catalog(at).model;
    return ordered([...Object.entries(methods).map((m) => method(m, told.get(m[0]), resources)),
      ...[...undeclared].map((name) => method([name, { disposition: 'UNDECLARED', effect: 'UNKNOWN', requirements: [] }], undefined, resources))], said, id);
  },
  'descriptor::Catalog::capability_diff': ([now, before, roles], said) => {
    const [{ model: next }, { model: last }] = [catalog(now), catalog(before)];
    const diff = M.capabilityDiff(last, next, Object.fromEntries(roles.map(({ args: [, selectors] }, i) => [i, selectors.map(selector)])));
    const change = ({ args: [name] }, i) => con('RoleChange', name, ...['gained', 'lost'].map((side, j) => ordered(diff.roles[i][side].map(bytes), said.args[0][i].args[j + 1])), ANY);
    return con('CapabilityDiff', roles.map(change),
      diff.effectChanges.map((c) => con('EffectChange', bytes(c.method), effect({ effect: c.from }), effect({ effect: c.to }))));
  },
  'descriptor::Catalog::expand_role': ([at, { args: [name, selectors] }], said) => {
    const { model } = catalog(at), role = selectors.map(selector);
    if (!M.validateRoleSelectors(model, [{ selectors: role }]).ok || !name.length) return err(ANY);
    return ok(ordered(M.keysFor({ scope: [], selectors: role }, model.keys).map((k) => bytes(k)), said.args[0]));
  },
  'descriptor::Catalog::offer_from_root': ([at, reply, call, limit, now], said) => {
    const { known, frames, now: clocked } = root(at, reply, now);
    return advice(known, frames, clocked, call, limit, said);
  },
  'client::Client::new': client,
  'client::Client::with_etag': ([at, etag], said) => {
    const one = live(at);
    if (!etag.length) return err(con('EmptyEtag'));
    remember(said, { ...one, state: { ...one.state, loadedDescriptorEtag: text(etag) } });
    return ok(ANY);
  },
  'client::Client::dispatch_root': ask,
  'client::Client::receive': hear,
  'client::Client::receive_malformed': ([at, asked]) => {
    const one = live(at), heard = M.acceptRootSnapshot(one.state, live(asked).tag, null, { domains: one.known.model.domains, now: 0 });
    one.state = heard.state;
    return heard.reason === 'SUPERSEDED' ? con('Ignored') : con('Cleared', con('Malformed'));
  },
  'client::Client::invalidate': ([at]) => { const one = live(at); one.state = M.evictRootSnapshot(one.state); return con('unit'); },
  'client::Client::sign_in': ([at, session]) => {
    const one = live(at);
    if (!session.length) return err(con('EmptySession'));
    one.state = M.rootSnapshotSignIn(one.state, text(session));
    return ok(con('unit'));
  },
  'client::Client::loaded_etag': ([at]) => { const etag = live(at).state.loadedDescriptorEtag; return etag ? some(bytes(etag)) : none; },
  // The model keeps the subject with the snapshot, and the crate for the session.
  'client::Client::subject_context': ([at]) => { const { active } = live(at).state; return active ? some(bytes(active.subjectContextId)) : ANY; },
  'client::Advice::offer': ([from, call, limit], said) => {
    const { known, frames, now } = adviser(from);
    return advice(known, frames, now, call, limit, said);
  },
};

function judge(line, value) {
  const name = line.slice(0, line.indexOf(' ')), run = CALLS[name.replace(/^&/, '')];
  if (!run) return forget(parse(line.slice(name.length), fixtures));
  const args = parse(line.slice(name.length), fixtures);
  try {
    return run(args, parse(value, fixtures)[0], line);
  } catch (error) {
    if (error instanceof Uncovered) return forget(args);
    throw error;
  }
}

let call = null;
for await (const line of createInterface({ input: process.stdin, crlfDelay: Infinity })) {
  if (line === 'reset') { slots = new Map(); continue; }
  if (line === 'roster') { console.log(Object.keys(CALLS).join(' ')); continue; }
  if (!line.startsWith('= ')) { call = line; continue; }
  console.log('= ' + print(judge(call, line.slice(2))));
}
