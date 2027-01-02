// Judge traces with the reference model in index.html. Reads a trace, a call
// and then the crate's value on each line, and answers each value with
// `= value`. The answer holds `_` for each part that the model does not state,
// so a call it knows nothing of is answered `= _`.

import { readFileSync } from 'node:fs';
import { createInterface } from 'node:readline';
import { Descriptors, Uncovered } from './descriptors.mjs';
import { difference } from './manifests.mjs';
import { Policies, carried, ceiling as limits, path, policy, selector } from './policies.mjs';
import { bindable, decode, plainMasks } from './requests.mjs';
import { ANY, con, none, parse, print, some, text, bytes } from './values.mjs';

const [indexPath, fixtures] = process.argv.slice(2);
const script = [...readFileSync(indexPath, 'utf8').matchAll(/<script>([\s\S]*?)<\/script>/g)].map((m) => m[1]).find((s) => s.includes('AuthzModel = '));
const host = { exports: {} };
new Function('module', script)(host);
const M = host.exports.MODEL, policies = new Policies(M);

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
const ceiling = (value) => { const limit = limits(value); return limit ? { ceiling: limit } : {}; };
const time = (stamp) => Number(stamp.args[0]) * 1000 + Number(stamp.args[1]) / 1e6;

/** The model reads milliseconds. */
function clock(...stamps) {
  if (!stamps.every(({ args: [seconds, nanos] }) => seconds >= 0n && nanos % 1000000n === 0n)) throw new Uncovered('a time between milliseconds');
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
  for (const { update } of args) if (update !== undefined) slots.delete(update);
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
    // Whether a wrong declaration of another API in the set matters, no rule says.
    const wrong = (other) => { const api = made.descriptors.api(other); return M.interpret(api, { fieldGuards: true }).errors.length > 0; };
    return RULES.includes(said.args[0].con) && !made.descriptors.others(text(symbol)).some(wrong) ? ok(ANY) : ANY;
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

function advice({ descriptors, model }, frames, at, call, limit, said) {
  const rpc = text(call.args[0]), options = { ...ceiling(limit), ...at };
  const available = M.methodAvailable(model, rpc, options);
  if (!available.available) return err(con(title(available.reason)));
  const m = model.methods[rpc];
  if (m?.disposition !== 'REQUIREMENTS') return ok(con('Atomic', con('Defer')));
  const body = decode(descriptors, m.input, call.args[1].con, call.args[2]), request = bindable(descriptors, m.input, m, body);
  const offer = M.offerDetailed(model, frames, model.domains, rpc, request, options);
  // An invalid request gives DEFER (§4.4). The model's offer does not look for
  // what makes a request invalid after it binds, but its batch status does.
  let refused;
  // Two paths under requests[] describe one list. Independent lists have no common batch index.
  const itemFields = M.itemContainers([m.batchItemBinding, m.writerBinding, ...m.requirements]);
  const emptyBatch = !offer.partial && itemFields.length === 1 && M.requestItemCount(request, itemFields) === 0;
  const judged = (one, told) => {
    if (one.con === 'DenyCeiling' || told?.con !== 'Defer') return one;
    refused ??= emptyBatch || !plainMasks(descriptors, m, body) || ![request.id, ...(request['requests[].id'] ?? [])].every((id) => !id || M.segmentOk(id))
      || invalid(model, rpc, request, offer.partial && offer.items);
    return refused ? ANY : one;
  };
  const [told, items] = said.con === 'Ok' ? said.args[0].args : [];
  if (!offer.partial) return ok(con('Atomic', judged(verdict(offer), told)));
  return ok(con('Partial', verdict({ verdict: offer.operation, reason: offer.reason }), offer.items.map((one, i) => judged(verdict(one), items?.[i]))));
}

const anchor = (name) => (path(name).length ? { resource: path(name).join('/') } : { serviceRoot: {} });
const scope = (value) => (value.con === 'Root' ? { serviceRoot: {} } : { [value.con.toLowerCase()]: path(value.args[0]).join('/') });

const PROFILE = { GrantShaped: 'PROFILE_GRANT_SHAPED', ScopedClaims: 'PROFILE_SCOPED_CLAIMS' };
const PROFILES = Object.fromEntries(Object.entries(PROFILE).map(([ours, theirs]) => [theirs, ours]));

function response(value) {
  const [stamp, profile, sets, contexts, unread] = value.args, [service, etag, subject, token, expires] = stamp.args;
  clock(expires);
  return {
    service: text(service), descriptorEtag: text(etag), subjectContextId: text(subject), snapshotToken: text(token),
    expireTime: new Date(time(expires)).toISOString(), profile: PROFILE[profile.con],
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

// A client that keeps one snapshot of the service root, or several (§3.8, §4.4).
function client([at, session, retention], said) {
  const known = catalog(at), service = known.model.apiService, many = retention.con === 'Multi';
  if (!session.length) return err(con('EmptySession'));
  remember(said, { known, many, state: many ? { service, sessionId: text(session) } : M.rootSnapshotState(service, text(session)) });
  return ANY;
}

/** What a client keeps when it drops its snapshots: the floor of the next query. */
const dropped = ({ many, state }) => (many ? { ...state, resetGeneration: (state.resetGeneration ?? 0) + 1, snapshots: [] } : M.evictRootSnapshot(state));
const frames = ({ many, state }, now) => (many ? state.snapshots ?? [] : M.rootSnapshotFrames(state, { now }));

function dispatch([at, anchors, maximum], said) {
  const one = live(at), { service, sessionId, currentToken } = one.state;
  if (!one.many) return anchors.length === 1 && !path(anchors[0]).length && maximum.con === 'GrantShaped' ? ask([at], said) : err(ANY);
  if (said.con !== 'Ok') throw new Uncovered('a refused query');
  slots.set(said.args[0].args[1].slot, { by: at.update, tag: M.snapshotRequestTag(one.state, sessionId, { service, maxProfile: PROFILE[maximum.con] }) });
  return ok(con('pair', con('Query', bytes(service), anchors, maximum, currentToken ? some(bytes(currentToken)) : none), ANY));
}

function ask([at], said) {
  if (live(at).many) return dispatch([at, [con('Name', bytes(''), [])], con('GrantShaped')], said);
  const one = live(at), { state, tag, request } = M.rootSnapshotDispatch(one.state);
  one.state = state;
  if (said.con === 'Ok') slots.set(said.args[0].args[1].slot, { by: at.update, tag });
  return ok(con('pair', con('Query', bytes(request.service), [con('Name', bytes(''), [])], con('GrantShaped'),
    request.minSnapshotToken === undefined ? none : some(bytes(request.minSnapshotToken))), ANY));
}

function hear([at, asked, reply, when], said) {
  const one = live(at), { by, tag } = live(asked);
  if (by !== at.update) throw new Uncovered('the query of another client');
  const [now] = clock(when), refresh = (heard) => con('Accepted', con(heard.refreshDescriptors ? 'RefreshDescriptors' : 'None'), ANY);
  if (one.many) {
    const heard = M.acceptNextSnapshot(one.state, response(reply), tag.sentMinToken, { ...tag, domains: one.known.model.domains, now });
    slots.set(at.update, { ...one, state: heard.state });
    if (heard.accepted) return refresh(heard);
    return said.con === 'Accepted' ? con('Rejected', ANY) : ANY;
  }
  const heard = M.acceptRootSnapshot(one.state, tag, response(reply), { domains: one.known.model.domains, now });
  slots.set(at.update, { ...one, state: heard.state });
  if (heard.accepted) return refresh(heard);
  if (heard.reason === 'SUPERSEDED') return con('Ignored');
  if (['Accepted', 'Ignored'].includes(said.con)) return con('Cleared', ANY);
  return ANY;
}

function garble([at, asked]) {
  const one = live(at);
  if (one.many) return ANY;
  const heard = M.acceptRootSnapshot(one.state, live(asked).tag, null, { domains: one.known.model.domains, now: 0 });
  one.state = heard.state;
  return heard.reason === 'SUPERSEDED' ? con('Ignored') : con('Cleared', con('Malformed'));
}

/** Replies by their bytes. The model reads no bytes, so it relies on what the crate decoded. */
let decoded = new Map();

/** The end of a fetch, with or without a reply. */
function finish([at, asked, sent, when], said) {
  if (sent.con === 'Typed') return hear([at, asked, sent.args[0], when], said);
  if (sent.con === 'Malformed') return garble([at, asked]);
  if (sent.con === 'RawBytes') {
    const read = decoded.get(print(sent.args[1]));
    if (!read) throw new Uncovered('a reply that was not decoded');
    if (read.con === 'Ok') return hear([at, asked, read.args[0], when], said);
    garble([at, asked]);
    return ANY;
  }
  const one = live(at), { by, tag } = live(asked);
  if (by !== at.update) throw new Uncovered('the query of another client');
  if (one.many) return ANY;
  const { sessionId, pending } = one.state, counts = pending !== null && pending === tag.generation && sessionId === tag.sessionId;
  if (!counts) return con('Ignored');
  one.state = { ...one.state, pending: null };
  return con('Unchanged');
}

function adviser(value) {
  if (value.con === 'client::RootSnapshot::advice') { const [at, reply, , now] = value.args[0].args; return root(at, reply, now); }
  if (value.con === 'client::Advice::with_profile') return { ...adviser(value.args[0]), maxProfile: PROFILE[value.args[1].con] };
  if (value.con !== 'client::Client::at') throw new Uncovered('another source of advice');
  const one = live(value.args[0]), [now] = clock(value.args[1]);
  return { known: one.known, frames: frames(one, now), now };
}

/** The keys that a client proves for all of a scope, or somewhere at all if the scope is the root. */
function allowed([from, at], said) {
  const { known: { model }, frames: kept, now, maxProfile } = adviser(from), scope = path(at), options = { now, maxProfile };
  const keys = Object.keys(model.keys).filter((key) => (scope.length
    ? M.isResourceName(model.resourcePatterns, scope) && M.evaluateScope(kept, model.domains, key, scope, options).result === 'ALLOW'
    : M.usableRegions(kept, model.domains, key, options).length));
  // The crate says apart from this whether it holds any evidence at all.
  return keys.length || said.con === 'some' ? some(keys.sort().map((k) => bytes(k))) : ANY;
}

/** The methods to list: declared, available, and with something to prove (§4.4). */
function listable({ model }, limit, now) {
  const kept = Object.entries(model.methods).filter(([name, m]) => m.disposition === 'REQUIREMENTS' && M.methodAvailable(model, name, { ...ceiling(limit), now }).available);
  return kept.map(([name, m]) => [name, m.requirements.filter((r) => !r.condition)]).filter(([, needs]) => needs.length);
}

function usable([from, at, limit], said) {
  const { known, frames: kept, now, maxProfile } = adviser(from), scope = path(at);
  const proven = listable(known, limit, now).filter(([, needs]) => {
    const found = needs.map((r) => (r.patterns.some((p) => M.reach(p, scope)) ? M.evaluateScope(kept, known.model.domains, r.key, scope, { now, maxProfile }) : { result: 'UNLOADED' }));
    return found.every(({ result, snapshot }) => result === 'ALLOW' && snapshot === found[0].snapshot);
  });
  return ordered(proven.map(([name]) => bytes(name)), said);
}

function discover([from, limit], said) {
  const { known, frames: kept, now, maxProfile } = adviser(from), told = new Map(said.map((one) => [text(one.args[0]), one.args[1]]));
  const place = (site) => con('Name', bytes(site.join('/')), site.map((s) => bytes(s)));
  const alike = (scope, holes) => [print(scope), ...holes.map(print).sort()].join();
  return ordered(listable(known, limit, now).map(([name, needs]) => [name, needs.map((r, i) => {
    const stated = told.get(name)?.[i]?.args[1] ?? [];
    const regions = new Map(M.usableRegions(kept, known.model.domains, r.key, { now, maxProfile }).map((one) => {
      const scope = place(one.path), holes = one.holes.map(place);
      const like = stated.find(({ args }) => alike(...args) === alike(scope, holes));
      const region = con('Region', scope, ordered(holes, like?.args[1]));
      return [print(region), region];
    }));
    return con('Coverage', bytes(r.key), ordered([...regions.values()], stated));
  })]).filter(([, covered]) => covered.every(({ args }) => args[1].length)).map(([name, covered]) => con('UsableMethod', bytes(name), covered)), said, (one) => text(one.args[0]));
}

// A deployment: a policy of one service, and who calls it (§3.3, §3.5, §3.6).
const DIRECT = con('Direct');

/** Handlers are a matter of the host, which the model does not have. */
function judged(known, document, direct, said) {
  const accepted = policies.accepts(known.model, document, direct);
  if (accepted === (said.con === 'Ok')) return accepted ? ok(ANY) : err(ANY);
  return (said.args[0].con === 'MissingHandler' && accepted) || policies.unjudged(known.model, document) ? ANY : accepted ? ok(ANY) : err(ANY);
}

function deploy(known, document, projection, said) {
  const made = { known, policy: policy(document), projection };
  remember(said, made);
  return judged(known, made.policy, projection.con === 'Direct', said);
}

function replace([at, document], said) {
  const one = live(at), next = policy(document);
  if (said.con === 'Ok') one.policy = next;
  return judged(one.known, next, one.projection.con === 'Direct', said);
}

function caller(value) {
  if ('slot' in value) return live(value);
  const [first, second] = value.args;
  switch (value.con) {
    case 'server::Caller::new': return { subject: text(first.args[0]), context: text(first.args[1]) };
    case 'server::Caller::with_ceiling': return { ...caller(first), limit: limits(second) };
    case 'server::Caller::with_grants': return { ...caller(first), mapped: second };
    default: throw new Uncovered('a caller');
  }
}

/** What a caller may do at one revision of the server's policy. */
function pinned(server, who) {
  const { known, policy: document, projection } = live(server), from = caller(who);
  const mapped = from.mapped && { replace: from.mapped.con === 'Replace', grants: carried(from.mapped, document) };
  const { rules, valid, secret, canName, nonprojecting } = policies.caller(known.model, document, { ...from, mapped, direct: projection.con === 'Direct' });
  const options = { canName, nonprojecting, ...(from.limit ? { ceiling: from.limit } : {}), handlerResolvesResiduals: true, ...(live(server).errors === 'SkipErrors' ? { authority: 'skipErrors' } : {}) };
  return { known, projection, document, from, rules, valid, secret, canName, nonprojecting, options };
}
const pin = ({ con: name, args }) => { if (name !== 'server::Server::pin') throw new Uncovered('a pin'); return { ...pinned(args[0], args[1]), revision: text(args[2]) }; };

const arm = (value) => (value.serviceRoot ? con('Root') : value.collection === undefined ? con('Resource', named(value.resource)) : con('Collection', named(value.collection)));
const named = (value) => con('Name', bytes(value), value ? value.split('/').map((s) => bytes(s)) : []);
const site = (value) => named(value.resource ?? '');

/** Drop claims that say again what a claim above them says. A direct
 *  projection states one for each grant, and the crate states the union. */
function union(groups) {
  const above = (a, b) => a.site.length < b.site.length && a.site.every((part, i) => part === b.site[i]);
  return groups.map((one) => ({ ...one, keys: one.keys.filter((key) => !groups.some((other) => above(other, one) && other.keys.includes(key))) })).filter(({ keys }) => keys.length);
}

/** The model's reply in the crate's order of claims, which the specification
 *  leaves open. Sets of keys then have to be numbered by first use. */
function reply(got, told, direct) {
  const ids = new Map(), sets = [], keysOf = new Map(got.keySets.map(({ id, keys }) => [id, keys]));
  const toldKeys = new Map((told?.args[2] ?? []).map(({ args: [id, keys] }) => [id, print(keys)]));
  const contexts = got.contexts.map((one, i) => {
    const signed = ({ args: [scope, id, kind, holes] }) => [print(scope), toldKeys.get(id), kind.con, print(holes)].join();
    const stated = one.claims.map(({ scope, keySet, kind, holes }) => ({ scope: arm(scope), site: scope.resource?.split('/') ?? [], keys: keysOf.get(keySet), kind: con(title(kind)), holes: holes.map(arm) }));
    const groups = (direct ? union(stated) : stated).map((group) => ({ ...group, keys: group.keys.map((k) => bytes(k)) }));
    const order = new Map((told?.args[3]?.[i]?.args[2] ?? []).map((group, j) => [signed(group), j]));
    const rank = (group) => order.get([print(group.scope), print(group.keys), group.kind.con, print(group.holes)].join()) ?? Infinity;
    const claims = groups.sort((a, b) => rank(a) - rank(b)).map(({ scope, keys, kind, holes }) => {
      const key = print(keys);
      if (!ids.has(key)) { ids.set(key, BigInt(ids.size + 1)); sets.push(con('KeySet', ids.get(key), keys)); }
      return con('Group', scope, ids.get(key), kind, holes);
    });
    return con('Context', site(one.anchor), one.requestedAnchors.map(site), claims, con(String(one.descendantsOmitted)));
  });
  return { sets, contexts };
}

function query([from, asked, view, aliases = []], said) {
  const { known: { model }, projection, from: who, rules, canName, nonprojecting } = pin(from);
  if (projection.con === 'Declarations') return err(con('QueryError', ANY, ANY));
  const [service, anchors, profile, floor] = asked.args, [source, proof, session] = view.args;
  if (source.con !== 'freshness::Source::current' || aliases.length) throw new Uncovered('a replica or an alias');
  const until = time(proof) <= time(session) ? proof : session;
  clock(until);
  const direct = projection.con === 'Direct', [maximum, budget] = projection.args;
  const lesser = !direct && maximum.con === 'GrantShaped' ? maximum : profile;
  const got = M.queryPermissionContexts(rules, model, {
    service: text(service), anchors: anchors.map(anchor), maxProfile: PROFILE[profile.con],
  }, { expireTime: new Date(time(until)).toISOString(), subjectContextId: who.context, descriptorEtag: 'e', snapshotToken: text(source.args[0]) },
  direct ? { direct } : { profile: PROFILE[lesser.con], canName, nonprojecting, ...(budget.con === 'some' ? { budget: Number(budget.args[0]) } : {}) });
  if (got.error) return err(con('QueryError', got.error === 'INVALID_ARGUMENT' ? con('InvalidQuery') : ANY, ANY));
  const told = said.con === 'Ok' ? said.args[0].args[1].args[0] : undefined, { sets, contexts } = reply(got, told, direct);
  return ok(con('new', ANY, con('QueryOutput', con('Response',
    con('Stamp', service, ANY, bytes(got.subjectContextId), bytes(got.snapshotToken), until), con(PROFILES[got.profile]), sets, contexts, 0n), ANY)));
}

/** What the caller's rules say of one name before any row is read. */
function check([from, key, at]) {
  const { known: { model }, rules } = pin(from), one = model.keys[text(key)];
  if (at.con !== 'some') throw new Uncovered('no name');
  if (!one) return con('UnknownKey', ANY);
  const target = path(at.args[0]);
  if (!one.patterns.some((p) => p.length === target.length && M.reach(p, target))) return con('Denied', ANY);
  const cell = M.projectCell(rules, one.key, target);
  return cell === 'CONDITIONAL' ? ANY : con(cell === 'ALLOW' ? 'Allowed' : 'Denied', ANY);
}

// A call, from its bytes to its answer (§4.3).

/** The parts of a refusal that the specification fixes: all of a denial, and the code of any other. */
function refusal({ code, message, permission, resource }) {
  const part = (value) => (value === undefined || code !== 'PermissionDenied' ? ANY : bytes(value));
  return err(con('new', ANY, con('Status', con(code), part(message), ANY, ANY, part(permission), part(resource), ANY, ANY)));
}

/** What the crate may say to a call with this answer. A call that is permitted
 *  can still be invalid, or meet a fault of the host. */
function due(said, answer) {
  if (answer?.code === undefined) return ANY;
  if (answer.code !== 'OK') return refusal(answer);
  return said.con === 'Err' && ['PermissionDenied', 'NotFound'].includes(said.args[0].args[1].args[0].con) ? ok(ANY) : ANY;
}
const waits = (said) => said.con === 'Ok' && said.args[0].con === 'Pending';
const faulty = (said) => said.con === 'Err' && said.args[0].args[1].args[0].con === 'ServerFault';
/** Whether the crate needs a row. It says so with this code to a host that named no revision. */
const wants = (said) => waits(said) || (said.con === 'Err' && said.args[0].args[1].args[0].con === 'FailedPrecondition');
/** The model holds every batch to the rules of AIP-231 to AIP-235, and the crate the standard ones. */
const standardBatch = (rpc) => /\/Batch(Get|Create|Update|Delete)/.test(rpc);
const carry = (said, made) => { if (waits(said)) slots.set(said.args[0].args[0].args[0].slot, made); };

function authorize(caller, given, said) {
  const call = given.con === 'request::EncodedCall::as_call' ? given.args[0] : given;
  if (!call.args) throw new Uncovered('a call from a gateway');
  const { model, descriptors } = caller.known, rpc = text(call.args[0]), m = model.methods[rpc], made = { caller, rpc, rows: [] };
  carry(said, made);
  if (m?.disposition !== 'REQUIREMENTS') return ANY;
  if (!caller.valid) return said.con === 'Ok' ? err(ANY) : ANY;
  if (caller.secret && faulty(said)) return ANY;
  const body = decode(descriptors, m.input, call.args[1].con, call.args[2]);
  if (m.writerBinding && !plainMasks(descriptors, m, body)) throw new Uncovered('a mask');
  made.request = bindable(descriptors, m.input, m, body);
  const code = policies.answer(model, caller, rpc, made.request);
  // The crate asks for a row even where the same predicate permits and forbids, and a batch may be found invalid after its rows are read.
  if (code === 'InvalidArgument' && !standardBatch(rpc)) return ANY;
  if (wants(said) && code !== 'OK' && (code === 'InvalidArgument' || caller.rules.some((rule) => rule.mayError)
    || policies.answer(model, { ...caller, rules: caller.rules.filter((rule) => rule.effect !== 'forbid' || rule.pred === null) }, rpc, made.request) !== code)) return ANY;
  return due(said, { code });
}

/** A row that the host read, or null if there is none in the collection. */
function row({ args: [name, revision, presence] }, caller) {
  if (caller.revision !== undefined && text(revision) !== caller.revision) throw new Uncovered('another revision');
  if (presence.con !== 'Member') return null;
  const { predicates, faults } = live(presence.args[0]);
  if (faults) throw new Uncovered('a fault of a rule');
  return { name: path(name), predicates: [...predicates].filter(([, values]) => values.size === 1).map(([key, [value]]) => [key, value]) };
}

function resume([at, evidence], said) {
  const { caller, rpc, request, rows, destination } = live(at), { model } = caller.known, m = model.methods[rpc];
  if (!request || m.requirements.some((r) => r.perItem)) throw new Uncovered('a batch');
  const seen = evidence.con === 'Row' ? evidence.args : evidence.con === 'Destination' ? evidence.args : evidence.con === 'Matches' ? evidence.args[1] : null;
  if (!seen) throw new Uncovered('other evidence');
  const made = { caller, rpc, request, rows: [...rows, ...seen.map((one) => row(one, caller)).filter(Boolean)], destination: evidence.con === 'Destination' ? path(seen[0].args[0]) : destination };
  carry(said, made);
  // An answer to something that was not asked is the host's fault.
  if (waits(said) || faulty(said)) return ANY;
  if (caller.rules.some((rule) => rule.mayError)) throw new Uncovered('a fallible rule');
  const { kind, field } = m.resourceTarget ?? m.requirements[0];
  // The model looks for the row of the addressed field only, and denies if that field is empty.
  if (kind === 'resource' ? !request[field]?.length : seen.some((one) => one.args.at(-1).con === 'Absent' || one.args.at(-1).con === 'NonMember')) throw new Uncovered('a row of another field');
  // The model knows of no method that makes one resource while it reads another.
  if (made.destination && m.writes !== 'create') throw new Uncovered('a custom creation');
  return due(said, kind === 'resource' || made.destination ? policies.settle(model, caller, rpc, request, made.rows, made.destination) : { code: policies.answer(model, caller, rpc, request) });
}

function observe([at, name, value]) {
  const { predicates } = live(at), key = text(name);
  if (!predicates.has(key)) predicates.set(key, new Set());
  predicates.get(key).add(value.con === 'true');
  return ANY;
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
  'descriptor::Catalog::manifest': ([at], said) => {
    if (said.con !== 'some') return ANY;
    const { model, descriptors } = catalog(at), found = difference(model, descriptors, JSON.parse(text(said.args[0])));
    return some(found ? bytes(found) : ANY);
  },
  'descriptor::Catalog::capability_diff': ([now, before, roles], said) => {
    const [next, last] = [catalog(now).model, before.con === 'some' ? catalog(before.args[0]).model : { methods: {}, keys: {} }];
    const diff = M.capabilityDiff(last, next, Object.fromEntries(roles.map(({ args: [, selectors] }, i) => [i, selectors.map(selector)])));
    const change = ({ args: [name] }, i) => con('RoleChange', name, ...['gained', 'lost', 'opened', 'closed'].map((side, j) => ordered(diff.roles[i][side].map(bytes), said.args[1][i].args[j + 1])), ANY);
    const [name, renamed] = [last, next].map(({ apiService }) => (apiService ? some(bytes(apiService)) : none));
    return con('CapabilityDiff', (last.apiService || '') === (next.apiService || '') ? none : some(con('ServiceChange', name, renamed)), roles.map(change),
      diff.effectChanges.map((c) => con('EffectChange', bytes(c.method), effect({ effect: c.from }), effect({ effect: c.to }))), ANY, ANY, ANY);
  },
  'descriptor::Catalog::expand_role': ([at, { args: [name, selectors] }], said) => {
    const { model } = catalog(at), role = selectors.map(selector);
    if (!M.validateRoleSelectors(model, [{ selectors: role }]).ok || !name.length) return err(ANY);
    return ok(ordered(M.keysFor({ scope: [], selectors: role }, model.keys).map((k) => bytes(k)), said.args[0]));
  },
  'descriptor::Catalog::offer_from_root': ([at, reply, call, limit, now], said) => {
    const { known, frames, now: clocked } = root(at, reply, now);
    return advice(known, frames, { now: clocked }, call, limit, said);
  },
  'store::Store::new': ([at, document, projection], said) => deploy(catalog(at), document, projection, said),
  'server::Server::new': ([at, document], said) => deploy(catalog(at), document, DIRECT, said),
  'store::Store::replace': replace,
  'server::Server::replace_policy': replace,
  'server::Server::register': ([at, , errors], said) => { remember(said, Object.assign(live(at), { errors: errors.con })); return ANY; },
  'server::Server::with_error_domain': ([at], said) => { slots.set(said.slot, live(at)); return ANY; },
  'server::Caller::new': ([identity], said) => { remember(said, caller(con('server::Caller::new', identity))); return ANY; },
  'server::Caller::with_ceiling': ([at, limit], said) => { slots.set(said.slot, caller(con('server::Caller::with_ceiling', at, limit))); return ANY; },
  'server::Caller::with_grants': ([at, grants], said) => { slots.set(said.slot, caller(con('server::Caller::with_grants', at, grants))); return ANY; },
  'server::Pin::query_permission_contexts': query,
  'server::Pin::query_with_aliases': query,
  'server::Server::query_permission_contexts': ([server, who, asked, view], said) => query([con('server::Server::pin', server, who), asked, view], said),
  'server::Pin::check': check,
  'server::Pin::authorize': ([from, call], said) => authorize(pin(from), call, said),
  'server::Pin::authorize_with_aliases': ([from, call, aliases], said) => { if (aliases.length) throw new Uncovered('an alias'); return authorize(pin(from), call, said); },
  'server::Server::authorize': ([server, who, call], said) => authorize(pinned(server, who), call, said),
  'server::flow::Pending::resume': resume,
  'policy::Facts::unknown': (_, said) => { slots.set(said.slot, { predicates: new Map() }); return ANY; },
  'policy::Facts::predicate_result': observe,
  'policy::Facts::evaluation_result': ([at]) => { live(at).faults = true; return ANY; },
  'client::Client::new': client,
  'client::Client::with_etag': ([at, etag], said) => {
    const one = live(at);
    if (!etag.length) return err(con('EmptyEtag'));
    remember(said, { ...one, state: { ...one.state, loadedDescriptorEtag: text(etag) } });
    return ok(ANY);
  },
  'client::Client::dispatch_root': ask,
  'client::Client::dispatch': dispatch,
  'client::Client::receive': hear,
  'client::Client::receive_malformed': garble,
  'client::Client::finish': finish,
  'context::Response::decode_protobuf': ([body], said) => { decoded.set(print(body), said); return ANY; },
  'context::Response::decode_protojson': ([body], said) => { decoded.set(print(body), said); return ANY; },
  'client::Client::invalidate': ([at]) => { const one = live(at); one.state = dropped(one); return con('unit'); },
  'client::Client::evict_expired': ([at, when]) => {
    const one = live(at), [now] = clock(when);
    if (one.many) {
      const { evicted, state } = M.evictExpiredSnapshots(one.state, { domains: one.known.model.domains, now });
      one.state = state;
      return BigInt(evicted);
    }
    if (!one.state.active || M.acceptExpireTime(one.state.active.expireTime, now)) return 0n;
    one.state = { ...one.state, active: null };
    return 1n;
  },
  'client::Client::retain_slots': ([at, maxSlots]) => {
    const one = live(at), limit = Number(maxSlots);
    if (one.many) {
      const { evicted, state } = M.retainSnapshotSlots(one.state, limit, { domains: one.known.model.domains });
      one.state = state;
      return BigInt(evicted);
    }
    if (!one.state.active || limit > 0) return 0n;
    one.state = { ...one.state, active: null };
    return 1n;
  },
  'client::Client::sign_in': ([at, session]) => {
    const one = live(at);
    if (!session.length) return err(con('EmptySession'));
    const { service, loadedDescriptorEtag, resetGeneration } = dropped(one);
    one.state = one.many ? { service, loadedDescriptorEtag, resetGeneration, sessionId: text(session) } : M.rootSnapshotSignIn(one.state, text(session));
    return ok(con('unit'));
  },
  'client::Client::refresh_catalog': ([at, next, etag], said) => {
    const one = live(at), known = catalog(next);
    if (!etag.length || known.model.apiService !== one.known.model.apiService) return err(ANY);
    Object.assign(one, { known, state: { ...dropped(one), loadedDescriptorEtag: text(etag) } });
    return ok(ANY);
  },
  'client::Client::loaded_etag': ([at]) => { const etag = live(at).state.loadedDescriptorEtag; return etag ? some(bytes(etag)) : none; },
  // The model keeps the subject with the snapshot, and the crate for the session.
  'client::Client::subject_context': ([at]) => {
    const { many, state } = live(at), subject = many ? state.subjectContextId : state.active?.subjectContextId;
    return subject ? some(bytes(subject)) : many ? none : ANY;
  },
  'client::Advice::allowed_keys': allowed,
  'client::Advice::usable_methods_at': usable,
  'client::Advice::discover': discover,
  'client::Advice::offer': ([from, call, limit], said) => {
    const { known, frames, now, maxProfile } = adviser(from);
    return advice(known, frames, { now, maxProfile }, call, limit, said);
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
  if (line === 'reset') { slots = new Map(); decoded = new Map(); continue; }
  if (line === 'roster') { console.log(Object.keys(CALLS).join(' ')); continue; }
  if (!line.startsWith('= ')) { call = line; continue; }
  console.log('= ' + print(judge(call, line.slice(2))));
}
