# Acceptance relations

How a conformance verdict is decided for each surface. A relation is listed as
**exact** only where the specification fixes the answer; **set-valued** where it
permits representational choice; **relational** where the property is an
equality between two runs. Every rule cites its section. The checker implementing
this is [`equivalence.js`](equivalence.js), tested by
[`equivalence.test.js`](equivalence.test.js).

## Exact surfaces

These compare by exact equality of the named value (after the opaque fields are
masked, below):

| Surface | Value | Section |
| --- | --- | --- |
| `decide`, `batchRequest`, `decideRequest` | verdict (`ALLOW`/`DENY`/`UNLOADED`/`DEFER`/`UNAVAILABLE`) and residual kinds | §1.2, §4.3, §4.4 |
| `authorize` | decision, reason, status, residual list | §4.3, §4.4 |
| `descriptor` | accept or the rejection reason | §4.2 |
| `effectiveMask` | the written-field set | §4.5, AIP-161 |
| `store` per commit | `accepted` and the retained store | §3.6 |
| `trace` / `rootTrace` per step | action, active/pending generations, refresh flag | §4.4 |
| `read`, `create`, `zeroMatch`, `wildcardGet`, `batch` | status string | §4.3, AIP-133, AIP-159, AIP-211 |
| `error` for opaque denials | the full `ErrorInfo` (code, message, reason, domain, metadata) | AIP-193, AIP-211 |
| `minSnapshot` | floor status | §3.8 |

A denial that must hide something (a hidden row, a non-member, an unknown alias)
is exact *including* the error payload: two such worlds MUST serialize identical
bytes (§4.3, §3.6).

## Set-valued surfaces

These accept a family of representations of one answer:

| Surface | Latitude | Equivalence rule | Section |
| --- | --- | --- | --- |
| `query` contexts | claim splitting/merging, hole order, key-set ids and ordering, context ordering | same covered name set per key and kind | §3.5, §3.6 |
| budgeted replies | withheld claims | a reply with `descendants_omitted = true` may carry a subset of the full claims; absence is never a denial | §4.1, §4.4 |
| protojson encoding | field order, whitespace, int64 as string | observed binary wire is the normative surface | §4.1 |
| profile choice | a server may answer at or below `max_profile` | accepted frames are those at or below the requested maximum | §3.5, §4.4 |

The claim equivalence decision: membership in a union of scope-minus-holes
regions changes only at the prefixes appearing as a scope or hole; therefore
testing every such prefix and its extension by one fresh segment decides
equality of the covered name sets exactly. Claims are grouped by key and kind
first, so an `ALLOW` never equals a `DENY`.

## Opaque fields

`snapshot_token`, `descriptor_etag` and `subject_context_id` are equality-only
(§3.8, §3.7, §4.1): they are masked before comparison and then checked
relationally:

- **unchanged** within one snapshot identity;
- **changed** when the effective grants, descriptors or subject change, and a
  changed `descriptor_etag` MUST trigger a descriptor refresh (§3.7).

A constant snapshot token never conforms (§3.8). A content-digest token is
acceptable only for Single-Snapshot or stateless clients (TH-09).

## Relational groups

Some headline properties are equalities between runs, not single outputs
(TH-03, TH-04, TH-07, TH-09, TH-17):

- **twin pairs**: two worlds that differ only in undisclosable rules MUST
  produce byte-identical serialized responses (and identical `ErrorInfo` for
  denials), at the same public stamp and disclosure settings (§3.6).
- **trace groups**: a sequence of deliveries with per-step assertions
  (non-resurrection, revision order, floor retention); a later step is related
  to the accepted frames of earlier steps, never to a single golden output
  (§4.4, §3.8).

## Per-class expectations

One wire input can have different correct verdicts per PICS claim; a corpus case
carries class-specific expectations rather than one golden answer:

- absent key is `UNLOADED` for a generic client, usable-nowhere for a client
  that knows its server is additive-complete out of band (§3.5);
- a Core client may `ALLOW` a guarded write that a Field-Guards server refuses;
  an opted-in client is exact (§4.5);
- a content-hash token is fatal for Multi-Snapshot and tolerated for Single
  (§3.8);
- direct-additive and indexed engines are wire-indistinguishable on complete
  additive responses, so engine conformance uses behavioral probes, never wire
  inspection (§3.5).

## Checker teeth

`equivalence.test.js` runs positive cases (merged vs split claims, hole order,
redundant narrower claims, declared withholding, opaque change) and negative
cases (dropped hole, extra region, `ALLOW` vs `DENY`, opaque reuse, silent
withholding). Three deliberately wrong checkers - hole-blind, kind-blind,
budget-blind - are shown to accept or reject a case the specification decides
the other way. If a mutant stops disagreeing, the test fails: that is what
keeps the checker honest.
