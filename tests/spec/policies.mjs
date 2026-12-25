// Read a policy and a caller into the rules that the reference model applies.

import { Uncovered } from './descriptors.mjs';
import { text } from './values.mjs';

export const path = (name) => name.args[1].map(text);
const cls = (value) => value.con.toUpperCase();
const type = (value) => (value.con === 'Any' ? '*' : text(value.args[0]));
export const selector = ({ args: [resource, action] }) => ({ type: type(resource), ...(action.con === 'Class' ? { cls: cls(action.args[0]) } : { op: text(action.args[0]) }) });
/** No ceiling is undefined, and an empty one permits nothing. */
export const ceiling = (value) => (value.con === 'Restricted' ? value.args[0].map(({ args }) => ({ type: type(args[0]), cls: cls(args[1]) })) : undefined);
export const pattern = (value) => value.args[0].map((atom) => (atom.con === 'Literal' ? text(atom.args[0]) : '*'));

/** A grant, whose modifiers wrap the call that makes it. */
function grant(value, roles) {
  const { con, args } = value;
  switch (con) {
    case 'policy::Grant::permit': case 'policy::Grant::forbid': {
      const [scope, selection] = args, named = selection.con === 'Roles' ? selection.args[0].map(text) : [];
      return {
        scope: path(scope), effect: con.split('::').pop(), unknownRole: selection.con === 'Roles' && (!named.length || named.some((name) => !roles[name])),
        selectors: selection.con === 'Roles' ? named.flatMap((name) => roles[name] ?? []) : selection.args[0].map(selector),
      };
    }
    case 'policy::Grant::when': return { ...grant(args[0], roles), condition: text(args[1]) };
    case 'policy::Grant::fallible': return { ...grant(args[0], roles), mayError: true };
    case 'policy::Grant::private': return { ...grant(args[0], roles), hidden: true };
    case 'policy::Grant::with_ceiling': return { ...grant(args[0], roles), ceiling: ceiling(args[1]) };
    default: throw new Uncovered('a grant');
  }
}

export function policy({ args: [roles, bindings, memberships, boundaries, parents, ceilings, asWritten] }) {
  const named = {}, repeated = new Set(roles.map(({ args: [name] }) => text(name))).size !== roles.length;
  for (const { args: [name, selectors] } of roles) named[text(name)] = selectors.map(selector);
  return {
    roles: named, repeated,
    grants: bindings.map(({ args: [who, what] }) => ({ [who.con.toLowerCase()]: text(who.args[0]), ...grant(what, named) })),
    memberships: memberships.map(({ args: [group, subject] }) => ({ group: text(group), subject: text(subject) })),
    boundaries: boundaries.map(({ args: [key, level] }) => ({ key: text(key), pattern: pattern(level) })),
    visibility: parents.map(({ args: [subject, scope] }) => ({ kind: 'declared', subject: text(subject), path: path(scope) })),
    ceilings: ceilings.map(({ args: [scope, limit] }) => ({ scope: path(scope), ceiling: ceiling(limit) })),
    asWrittenTypes: asWritten.map(text),
  };
}

/** The grants that a credential carries. */
export const carried = (value, { roles }) => value.args[0].map((one) => grant(one, roles));

const CODES = { PERMISSION_DENIED: 'PermissionDenied', INVALID_ARGUMENT: 'InvalidArgument', NOT_FOUND: 'NotFound', ALREADY_EXISTS: 'AlreadyExists', UNIMPLEMENTED: 'Unimplemented' };

export class Policies {
  constructor(M) { this.M = M; }

  /** The model's store for these grants, each a binding. */
  store(model, { ceilings, memberships, boundaries, visibility, asWrittenTypes }, grants) {
    const rules = this.M.rulesFromGrants(grants.map((one) => this.M.narrowGrant(one, ceilings)), model.keys);
    return {
      descriptor: model, resources: model.resources, roles: [], memberships, boundaries, visibility, asWrittenTypes,
      bindings: grants.map(({ subject, group }, i) => ({ ...rules[i], ...(group === undefined ? { subject } : { group }), roles: [] })),
    };
  }

  /** Whether the model accepts a whole policy, for one of the two projections. */
  accepts(model, policy, direct) {
    const { M } = this, { roles, repeated, grants, ceilings } = policy;
    const limits = M.directGrants([], model.keys, ceilings).ok && grants.every(({ ceiling }) => M.normalizeCeiling({ ceiling }).valid);
    if (repeated || !limits || grants.some((one) => one.unknownRole) || !M.validateRoleSelectors(model, roles).ok || !M.validateRoleSelectors(model, grants).ok) return false;
    const store = this.store(model, policy, grants);
    if (store.bindings.some((one) => one.invalidSite || one.invalidSelectors) || !this.narrows(model, ceilings, grants)) return false;
    // A direct projection holds only permits whose holders can name them, and declares no boundary (§3.5).
    if (direct && (!M.directGrants(grants, model.keys, ceilings).ok || policy.boundaries.length)) return false;
    return M.acceptPolicyTransaction(store, []).accepted;
  }

  /** Whether no permit sits above a ceiling that would take a key from it (§3.3). */
  narrows(model, ceilings, grants) {
    return grants.every(({ scope, selectors, effect, ceiling }) => effect === 'forbid' || this.M.directGrants([{ scope, selectors, ceiling }], model.keys, ceilings).reason !== 'CEILING_ABOVE');
  }

  /** Whether the document holds something that the model does not judge: a
   *  sight of the root, of no scope or of a resource that no method reads, a boundary off its
   *  key's levels, or a subject's own permit that is private or, on another reading, grants nothing. */
  unjudged(model, { visibility, boundaries, ceilings, grants }) {
    const { M } = this, read = new Set(Object.entries(model.methods).filter(([name]) => /^(Get|List)/.test(name.split('/').pop())).map(([, m]) => m.resourceTarget?.type));
    const types = (site) => model.resources.filter(({ patterns }) => patterns.some((p) => p.length === site.length && M.reach(p, site)));
    return visibility.some(({ path: site }) => !site.length || !M.isResourceName(model.resourcePatterns, site) || types(site).some(({ type }) => !read.has(type)))
      || grants.some((one) => one.effect === 'permit' && one.subject !== undefined && (one.hidden || !M.keysFor(M.narrowGrant(one, ceilings), model.keys).length))
      || boundaries.some(({ key, pattern: level }) => !(model.keys[key]?.patterns ?? []).some((p) => p.length >= level.length && M.regionsOverlap(
        { path: level, holes: [] }, { path: p.slice(0, level.length), holes: [] }, [p])));
  }

  /** What a caller may do: its rules, and the names it may learn. */
  caller(model, policy, { subject, limit, mapped, direct }) {
    const { M } = this, durable = mapped?.replace ? [] : policy.grants;
    const grants = [...durable, ...(mapped?.grants ?? []).map((one) => ({ ...one, subject }))];
    const store = this.store(model, policy, grants), narrowed = this.store(model, policy, M.underCeiling(grants, limit));
    return {
      rules: M.policyStoreRules(narrowed, subject),
      // Whether the server can use what the caller brings, or is at fault (§3.3, §3.5).
      valid: [{ ceiling: limit }, ...grants].every((one) => M.normalizeCeiling(one).valid) && this.narrows(model, policy.ceilings, M.underCeiling(grants, limit)) &&
        !narrowed.bindings.some((one) => one.invalidSite || one.invalidSelectors) && (!direct || M.directGrants(grants, model.keys, policy.ceilings, limit).ok),
      // The model reads no private grant of a caller, whose server is at fault if it cannot stay hidden (§3.6).
      secret: Boolean(mapped?.grants.some((one) => one.hidden)),
      canName: (site) => M.storeCanName(store, subject, site),
      // A key shows nothing above the level that its private rules may sit at (§3.6).
      nonprojecting: (key, site) => policy.boundaries.some((one) => one.key === key && one.pattern.length > site.length && M.reach(one.pattern, site)),
    };
  }

  /** What a server answers before it reads a row (§4.3): the code of a refusal,
   *  OK if nothing is left to ask, or undefined if something is. */
  answer(model, { rules, options }, rpc, request) {
    const { decision, reason, status, residuals } = this.M.authorizeRequest(rules, model, rpc, request, options);
    if (decision === 'UNIMPLEMENTED') return CODES.UNIMPLEMENTED;
    // The model takes a batch whose items need no permission this time for one without items.
    const m = model.methods[rpc], items = m.requirements.filter((r) => r.perItem);
    if (reason === 'BATCH' && items.length && items.every((r) => r.condition && request[r.condition] !== true) && items.some((r) => request[r.field]?.length)) return undefined;
    if (decision === 'DENY') return reason === 'SERVER_FAULT' || reason === 'UNDECLARED' ? undefined : CODES[status ?? 'PERMISSION_DENIED'];
    return decision === 'PROCEED' && !residuals.length ? 'OK' : undefined;
  }

  /** What a server answers in the end to a call on one resource, or that makes
   *  one, once it has read these rows. */
  settle(model, { rules, options }, rpc, request, rows, destination) {
    const { status, error } = this.M.handleResourceRequest(rules, model, rpc, request, { rows, createDestination: destination }, options);
    return status === 'OK' ? { code: 'OK' } : { code: CODES[status], message: error.message, permission: error.metadata.permission, resource: error.metadata.resource };
  }
}
