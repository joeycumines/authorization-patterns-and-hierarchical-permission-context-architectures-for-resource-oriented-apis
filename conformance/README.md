# Conformance contract (PICS / PIXIT)

This directory defines what an implementation can *claim* to conform to, in a
machine-readable way, for the v1.8 authorization specification
([`index.html`](../index.html)). A claim is a JSON **PICS**
([`pics.schema.json`](pics.schema.json)); the harness configuration that is not a
claim is a JSON **PIXIT** ([`pixit.schema.json`](pixit.schema.json)). Validate
either with the zero-dependency checker:

```sh
node conformance/check.js path/to/pics.json
node conformance/check.js --selftest          # every example in examples/
```

`check.js` enforces the JSON-Schema subset used by the two schemas plus the
cross-field rules the schema cannot express. A claim the checker rejects is not
conformance; it is a claim the specification cannot honour.

## Product classes

A PICS claims one or more classes. The classes are the W3C classes-of-products
axis; a class names a surface, not a strength.

| Class | The surface | Minimum profile |
| --- | --- | --- |
| `descriptor-interpreter` | Interprets a `FileDescriptorSet` into methods, requirements, keys and effects per §4.2 Rules 1-12, including the build-rejection table. | Declarations |
| `server-interceptor` | `authorizeRequest`: binds declared targets, decides from request + grants, returns residuals (§4.3, §4.4). | Declarations |
| `projector-direct` | Direct additive projection: `effective_grants(ctx)` expanded with startup `K(g)`, additive-only guardrail, scoped ceilings (§3.5). | Grant-Shaped |
| `projector-indexed` | Indexed Grant-Shaped or Scoped Claims projection with the descendant-rule index and privacy boundaries (§3.6). | Grant-Shaped |
| `policy-store` | Policy transactions: commit admissibility, Sight/PrivacyBoundary, as-written prohibition (§3.6, §5). | Declarations |
| `client-single-snapshot` | The Single-Snapshot Client: one active root snapshot, retained `lastToken`, descriptor ETag tracking (§4.4). | Grant-Shaped |
| `client-multi-snapshot` | The Multi-Snapshot Client: several snapshots, per-anchor supersession, concurrent in-flight rules (§4.4). | Grant-Shaped |
| `client-static-availability` | Static availability from descriptors and an optional credential ceiling alone (`method_available`, §4.4). | Declarations |
| `wire-codec` | The grouped ProtoJSON envelope: pack, receive, canonical fields, key-set table bounds (§4.1, §4.2). | Declarations |
| `field-guards` | The optional §4.5 extension: written-field extraction and guard enforcement on both server and opting-in client. | Declarations |
| `manifest-consumer` | A first-party browser consuming the authenticated interpretation manifest instead of raw descriptors (§4.2). | Declarations |
| `agent-effect-gating` | An MCP/agent host that gates tools on derived effect and consent (§3.2, §3.7). | Declarations |

A class's unsupported behavior is the specification's own: a method with no
interpretable declaration is excluded by static availability under a read-only
credential and otherwise defers to the server (§4.4); an unimplemented RPC is
never offered (AIP-151, §4.3); a handler policy is always deferred (§3.2). No
class may claim a behavior the specification assigns to a handler or to
deployment trust.

## Wire profiles

The three profiles nest (§3.5): `DECLARATIONS` < `GRANT_SHAPED` <
`SCOPED_CLAIMS`. A claim lists each profile it implements; `check.js` rejects a
claim that skips a level. A Grant-Shaped claim is a Scoped Claims context that
happens to contain only hole-free ALLOW claims.

## Composable choices

Every cell of the §3.5 table is declared. Unsupported is a rejection, never an
assumption:

| Choice | Values | When a value cannot be claimed |
| --- | --- | --- |
| `projectionEngine` | `direct-additive`, `indexed` | Direct projection requires an additive-only policy; a forbid, condition, possible error, private rule, malformed ceiling or permit above a narrower scoped ceiling is a server fault (§3.5). Indexed projection is required instead. |
| `privateRules` | `none`, `privacy-boundaries` | Privacy boundaries require the §3.6 authoring invariant and a cross-caller shared monotonic revision; without it, claims above a private rule's boundary would leak (Counterexample 3). |
| `responseBudgets` | `complete`, `budgeted` | A budgeted response sets `descendants_omitted`; absence of a claim is never a denial (§4.1, §4.4). |
| `entitlementSourcing` | `one-current-source`, `native-federated-store`, `lagging-replicas` | Lagging replicas require monotonic revision tokens and `min_snapshot_token` fencing, or a revocation can roll back (§3.8, TH-09). |
| `snapshotTokens` | `per-response-unique`, `non-repeating-token-bound`, `monotonic-revision`, `pure-content-digest` | A pure content digest is unsafe with Multi-Snapshot Clients (ABA rollback, expiry resurrection, §3.8). A constant token never conforms. |
| `proofCaching` | `uncached`, `shared` | A shared cache must key by every proof input (§3.8, TH-24); a missing component fails closed. |
| `clientRetention` | `stateless`, `single-snapshot`, `multi-anchor` | The three §4.4 modes exactly. A Multi-Snapshot claim needs non-repeating tokens. |
| `descriptorDelivery` | `bundled`, `first-party-manifest`, `http-file-descriptor-set`, `reflection` | A manifest is served over the service's own authenticated HTTPS transport with `ETag = descriptor_etag` (§4.2, TH-26). |
| `fieldGuards` | `disabled`, `enabled` | Enabled requires the `field-guards` class and extension; Core clients that ignore guards are a deliberate §4.5 exception, not a conformance claim. |

## Cells that are unclaimable until the specification rules them

The following cells are known-unspecified. A PICS cannot claim them: the
behavior is either stated nowhere or left to the deployment. They are listed
here so no implementer silently assumes a behavior (see `blueprint` knowledge
for the source inventory):

- numeric limits for budgets, payload size, anchors, batch sizes and key-set tables;
- authority retirement across revisions;
- manifest schema and versioning beyond ETag and transport;
- the error for an unregistered `handler_policy` name;
- the algorithm by which a server chooses a profile at or below `max_profile`;
- the runtime error code for malformed FieldMask paths;
- visibility rules for local non-represented parents and unreachable parents (§3.6 leaves them to the deployment);
- the segment grammar whitelist (the JS `segmentOk` is a blacklist; prose only recommends RFC 1123 lowercase);
- deny-on-forbid-error under the skip-errors authority (a safer default, not a MUST);
- ProtoJSON prose gaps: unknown JSON fields, duplicate keys, floating-point numbers, enum-name case, single value for a repeated field.

Until a cell is ruled by the specification, a claim must leave it out; the
checker's schema has no value for it.

## Non-conformance of the fixture path

The envelope-free fixture evaluators in the reference model (`fixtureOffer`
and the envelope-free `offer`/`evaluate` replay used by §4.6) are **not
conformant production surfaces**. They synthesize missing envelope fields and
skip malformed frames (§4.6, TH-18). A PICS cannot claim them; a runner must
fence them explicitly. Production classes consume only complete, validated
snapshots.

## Oracle protocol v1 and verdicts

The internal differential backend is the line-JSON protocol in
[`oracle-v1.schema.json`](oracle-v1.schema.json): one JSON request per line,
exactly one `ok`-or-`error` response per line, with per-record error isolation
(tested by [`oracle-protocol.test.js`](oracle-protocol.test.js) against the
compiled oracle). It is not yet a hardened public surface; a public runner adds
input caps, per-case timeouts and crash isolation.

Runner verdicts are `pass`, `fail`, `skip`, `not-applicable`, `inconclusive`,
`error`. An exceeded PIXIT limit (input size or timeout) is `inconclusive`,
never `pass`; an adapter or harness crash is `error`, distinct from a `fail`
that the IUT's output earned.

## PIXIT

A PIXIT declares how the harness reaches the implementation (v1 stdio line-JSON),
the adopter's private extension numbers (the reference schema's 51001/51002/51003
are examples, not wire guarantees), which test doubles supply deployment inputs
(Sight, aliases, faults, row facts, virtual clock), and resource limits. A PIXIT
never carries expectations: those stay in the runner and the corpus.
