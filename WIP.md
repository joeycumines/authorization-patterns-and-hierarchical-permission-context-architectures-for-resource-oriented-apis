Read DIRECTIVE.txt, blueprint.json and AGENTS.md first. The execution goal is active.

Use fresh directories for each extraction. Never edit a generated definition.
Keep application proofs and reduction checks separate.

Use `gmake -f config.mk ae` to rebuild Aeneas, `app` for the original LLBC,
`probe NAME=bounded` etc. for smaller tests, and `proofs OPTIONS=...` for
the local Lean backend. `autotest NAME=bounded` runs an upstream -checks
translation; `theorem MODULE=Bounded` checks those actual definitions and
the adjacent proof leaf using a disposable olean directory.

Frozen strict translation 339cf10f... includes the production GetWidget path.
`gmake -s -f config.mk lean OPTIONS='-s 262144 -M 16384 GetWidget.lean'`
passed full trace rfl and #reduce. `DescriptorCheck.lean` independently
checks complete outer framing. `gmake -s -f config.mk lean OPTIONS=Check.lean`
walks the kernel closure. `Varint`, `Fixed`, `Field` prove numeric and field
results for arbitrary inputs. Root still needs all proof imports and laws.

Sol proof leaves on the frozen translation: Utf8, Prefix, Evidence, Selectors
and Record returned and built. Frame, Time, NameParse, NameBytes, Pattern
and Service handbacks pending. Authoring returned. Lead's Segments, Hierarchy,
Lookup, Selection, Decision, Preview, Policy, Expansion, Proposition,
Assignments, Storage and Construction built or passed single-file checks.
Policy instantiates RuleLaws, proving exact decisions and read.finish. Next
instantiate Expansion.Reachability from Pattern, prove the validated grant
roster and caller histories, and continue deriving descriptor admission.
Review of the toolchain in progress. Do not
replace Generated under the workers. Use `gmake -s -f config.mk next` to
translate changes into D/staging and `leaf MODULE='Laws Utf8 ...'` to check
the changed proofs in that separate directory. Keep the proof project
unique. Rust fixes for wrong tag kinds, foreign ceilings and availability
need Record, Authoring, Selectors updates. D and B come from config.mk.

Isolated Charon CI-mode test + clippy passed. Isolated serial Aeneas tests
and the local upstream Lean build passed. Upstream generated snapshots are
staged. Rerun strict extraction with expanded LLBC and proof/inputs.py.
Candidate ec092ac1 in D/candidate has new fixed Record and Selectors laws;
use `N="$D/candidate"` in config.mk leaf or reduce. D/inventory independent
regeneration on the formatted working tree matched. Do not overwrite
either D/staging (Ceiling proof worker) or D/candidate (Registration,
Symbol); Roles and RoleDiff returned and built. Check.lean passed there
through Evolution and Resolver. ListWidgets.lean rfl and #reduce passed on
both real bundles and team B List. See blueprint for counts. Continue
closing ResourceLaw, Reachability, LimitLaw, ServiceBound, OneMeaning
and exact binding. Next Rust builds use a fresh directory passed as N.
Production request/binary.rs now has an iterative frame stack. The Get
unknown-group regression passes. Aeneas: new mutable indexing laws and
bounded-slices regression staged. Use N="$D/fresh" EXTRA="$D/lean-dev:"
for new extraction and law checks. D/ingress2 hit InterpMatchCtxs:201
at short-circuit indexing in Decoder::nested. Recheck after reading
child_is_map before the branch. Update Field.lean for factored tag and
length and run the full wire-to-effect checks. Most of v1.8 and the
composed universal proof remain. No broad Rust delegation yet.
