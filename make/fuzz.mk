# make/fuzz.mk: fuzz the Rust crate, and compare what the fuzzer keeps with
# other implementations.
#
# A target is a file fuzz/targets/<target>.rs. It turns bytes into a trace, a
# sequence of calls to the crate, and a panic or a broken invariant is a
# finding. Only the crate guides an engine and only the crate is covered. A
# peer is another program that runs the same traces, in its own process and
# after the fact:
#
#   gmake fuzz.run.client FUZZ_SECONDS=600
#   gmake fuzz.compare.client
#   gmake fuzz FUZZ_ENGINE=libfuzzer && gmake fuzz.compare
#
# The `lean` peer is the crate's own translation, compiled. It must agree with
# the crate, so a mismatch is a bug in a compiler, a translator, a library
# model or this harness. Besides those it trusts the layout that compiled Lean
# gives slices, which the proofs do not cover.
#
# The `spec` peer is the reference model in index.html, which was written from
# the specification and not from the crate. It judges what descriptors declare,
# offers, and a client's snapshots. Where the two differ, the specification
# says which is wrong.
#
# The `go` peer is hack/wire-peer. It reads and writes the same messages with
# protobuf-go and calls the same routes with vanguard, which know nothing of
# this crate. Each difference it allows names the document that permits it.
#
# To add a target, add its world and its file. To add an engine, add a feature
# of its name to fuzz/Cargo.toml, its name to FUZZ_ENGINES, and here or in
# project.mk, where $(1) is the target:
#
#   FUZZ_ENGINE_TOOL.<name>   the cargo subcommand it needs, and its version
#   FUZZ_ENGINE_BUILD.<name>  the command that builds a target
#   FUZZ_ENGINE_RUN.<name>    the command that explores one
#   FUZZ_ENGINE_MERGE.<name>  the command that copies to the directory $(2) the
#                             kept inputs that matter
#
# To add a peer, add its name to FUZZ_PEERS, and:
#
#   FUZZ_PEER_CMD.<name>      a command that reads a call on one line and the
#                             crate's value on the next, and answers each call
#                             with `= value` or `! reason`. `_` stands for a
#                             part that the peer has no answer for, and `reset`
#                             on a line starts a new trace
#   FUZZ_PEER_DEPS.<name>     the files to build before it runs
#   FUZZ_PEER_WORLDS.<name>   the targets it implements, by default all
#
# The programs under examples/ are tried by what they do. Each of FUZZ_SERVERS
# and FUZZ_CLIENTS gets the raw inputs of a deployment, and nobody tells it what
# is expected. An answer passes if the specification permits it, so it need not
# be the crate's. Then each client advises on calls to each server:
#
#   gmake fuzz.behavior
#   gmake fuzz.behavior.server.go FUZZ_SECONDS=600 FUZZ_SEED=1000
#   gmake fuzz.behavior.both.rust.ts
#   gmake fuzz.behavior.client.ts FUZZ_CASES=<file>
#
# What fuzz/src/behavior/peer.rs says of the exchange is what a further server
# or client has to do. Name it here with FUZZ_SERVER_CMD.<name> and
# FUZZ_SERVER_DEPS.<name>, or FUZZ_CLIENT_CMD.<name> and FUZZ_CLIENT_DEPS.<name>.
#
# A finding is an input under FUZZ_OUT_DIR/findings, and fuzz.run fails until
# it is moved away. To make one smaller, with the peer it differs on unless it
# panics:
#
#   gmake fuzz.shrink.client FUZZ_INPUT=<file> [FUZZ_PEER=lean]
#
# A new corpus starts from an input for each state transition that a quick
# search finds. Run fuzz.seed again after changing a world.
#
# FUZZ_SECONDS, FUZZ_JOBS, FUZZ_SEEDS, FUZZ_RANDOM and FUZZ_ARGS also accept
# .<target>.

FUZZ_DIR ?= $(PROJECT_ROOT)/fuzz
FUZZ_TARGETS ?= $(sort $(basename $(notdir $(wildcard $(FUZZ_DIR)/targets/*.rs))))

# Builds and reports, then the inputs that campaigns collect. Only
# fuzz.distclean removes the second.
FUZZ_OUT_DIR ?= $(PROJECT_ROOT)/.rust-out/fuzz
FUZZ_CORPUS_DIR ?= $(PROJECT_ROOT)/.rust-out/corpus

# The traces that the tests replay, and the size they may reach together. The
# published crate carries them. They reach each part of the crate that a kept
# input reaches, unless only a trace of more than 16 KiB does.
FUZZ_TRACES_DIR ?= $(PROJECT_ROOT)/tests/supplemental/traces
FUZZ_TRACES_BYTES ?= 4000000

# Faults that the stored traces must show. Each is the name of one change that
# cargo-mutants can make to the crate, with dots for its spaces.
FUZZ_MUTANTS_VERSION ?= 27.1.0
FUZZ_FAULTS ?= \
	replace.Name::covers.->.bool.with.true \
	replace.Pattern::overlaps.->.bool.with.false \
	replace.Region::covers.->.bool.with.true \
	replace.Catalog::is_collection.->.bool.with.true \
	replace.Ceiling::permits.->.bool.with.true \
	replace.Rule::selects.->.bool.with.true \
	replace.push_writer_check.with \
	replace.hoisted_conflict.->.bool.with.false \
	replace.outside_parent.->.bool.with.false \
	replace.Facts::predicate_result.with \
	replace.Timestamp::is_expired_at.->.bool.with.false \
	replace.Source::accepts.->.bool.with.true \
	replace.Client::invalidate.with \
	replace.requested_lists_collide.->.bool.with.false \
	replace.push_utf8.with

# Engines need a nightly compiler. This is the one the translation is pinned to.
FUZZ_TOOLCHAIN ?= $(PROOF_RUST_TOOLCHAIN)
FUZZ_CARGO ?= cargo
FUZZ_CARGO_FLAGS ?= --locked --offline

FUZZ_ENGINE ?= libfuzzer
FUZZ_ENGINES ?= libfuzzer libafl afl
FUZZ_SECONDS ?= 60
FUZZ_JOBS ?= 1
FUZZ_ARGS ?=
# Inputs that the search for seeds tries, which is the same search each time.
FUZZ_SEEDS ?= 100000

FUZZ_PEERS ?= lean spec go
# The input that fuzz.shrink works on, and the peer it differs on, if any.
FUZZ_INPUT ?=
FUZZ_PEER ?=
# Reproducible random traces to run besides the corpus.
FUZZ_RANDOM ?= 200

FUZZ_ENGINE_TOOL.libfuzzer ?= fuzz 0.13.2
FUZZ_ENGINE_BUILD.libfuzzer ?= $(_fuzz_libfuzzer) build $(_fuzz_libfuzzer_flags) $(1)
FUZZ_ENGINE_RUN.libfuzzer ?= $(_fuzz_libfuzzer) run $(_fuzz_libfuzzer_flags) $(1) "$(FUZZ_CORPUS_DIR)/$(1)" -- \
	-artifact_prefix="$(FUZZ_OUT_DIR)/findings/$(1)/" -max_total_time=$(call _fuzz_get,FUZZ_SECONDS,$(1)) \
	-fork=$(call _fuzz_get,FUZZ_JOBS,$(1)) -len_control=100 -max_len=8192 -timeout=20 $(call _fuzz_get,FUZZ_ARGS,$(1))
FUZZ_ENGINE_MERGE.libfuzzer ?= $(_fuzz_libfuzzer) run $(_fuzz_libfuzzer_flags) $(1) -- \
	-merge=1 -max_len=8192 "$(2)" "$(FUZZ_CORPUS_DIR)/$(1)"

# The other engines copy every input that they start from, so a run writes to a
# directory of its own and what is new there is kept. Each runs one job.
_fuzz_own = out="$(FUZZ_OUT_DIR)/$(FUZZ_ENGINE)-runs/$(1).$$(date +%Y%m%dT%H%M%S)" && mkdir -p "$$out/inputs"
_fuzz_keep = "$(_fuzz_tool)" keep "$(FUZZ_CORPUS_DIR)/$(1)"

# LibAFL takes the options of libFuzzer except for the time limit, so timeout
# ends it.
FUZZ_TIMEOUT ?= timeout
FUZZ_ENGINE_TOOL.libafl ?= fuzz 0.13.2
FUZZ_ENGINE_BUILD.libafl ?= CARGO_TARGET_DIR="$(FUZZ_OUT_DIR)/libafl" $(FUZZ_CARGO) +$(FUZZ_TOOLCHAIN) \
	fuzz build --fuzz-dir "$(FUZZ_DIR)" --features libafl $(1)
FUZZ_ENGINE_RUN.libafl ?= $(_fuzz_own) && cd "$$out" && { \
	$(FUZZ_TIMEOUT) $(call _fuzz_get,FUZZ_SECONDS,$(1)) "$(FUZZ_OUT_DIR)"/libafl/*/release/$(1) \
	-artifact_prefix="$(FUZZ_OUT_DIR)/findings/$(1)/" -max_len=8192 -timeout=20 \
	$(call _fuzz_get,FUZZ_ARGS,$(1)) inputs "$(FUZZ_CORPUS_DIR)/$(1)"; \
	ended=$$?; $(_fuzz_keep) inputs && test $$ended -eq 124; }

# The settings let AFL++ run on a host as it is.
FUZZ_ENGINE_TOOL.afl ?= afl 0.19.2
FUZZ_ENGINE_BUILD.afl ?= CARGO_TARGET_DIR="$(FUZZ_OUT_DIR)/afl" $(FUZZ_CARGO) +$(FUZZ_TOOLCHAIN) afl build \
	--release $(FUZZ_CARGO_FLAGS) --manifest-path "$(FUZZ_DIR)/Cargo.toml" --features afl --bin $(1)
FUZZ_ENGINE_RUN.afl ?= $(_fuzz_own) && \
	AFL_NO_UI=1 AFL_SKIP_CPUFREQ=1 AFL_NO_AFFINITY=1 AFL_FAST_CAL=1 AFL_I_DONT_CARE_ABOUT_MISSING_CRASHES=1 \
	AFLRS_NO_UPDATE_CHECK=1 $(FUZZ_CARGO) +$(FUZZ_TOOLCHAIN) afl fuzz -i "$(FUZZ_CORPUS_DIR)/$(1)" \
	-o "$$out/inputs" -G 8192 -t 20000 -V $(call _fuzz_get,FUZZ_SECONDS,$(1)) $(call _fuzz_get,FUZZ_ARGS,$(1)) \
	-- "$(FUZZ_OUT_DIR)/afl/release/$(1)" && $(_fuzz_keep) "$$out/inputs/default/queue" && \
	find "$$out/inputs/default/crashes" "$$out/inputs/default/hangs" -name 'id*' \
		-exec "$(_fuzz_tool)" keep "$(FUZZ_OUT_DIR)/findings/$(1)" {} +

FUZZ_PEER_CMD.lean ?= "$(PROOF_REPLAY)" "$(PROJECT_ROOT)/tests/fixtures"
FUZZ_PEER_DEPS.lean ?= $(PROOF_REPLAY)
FUZZ_PEER_CMD.spec ?= $(NODE) "$(SPEC_DIR)/peer.mjs" "$(INDEX_HTML)" "$(PROJECT_ROOT)/tests/fixtures"
FUZZ_PEER_DEPS.spec ?= $(INDEX_HTML) $(wildcard $(SPEC_DIR)/*.mjs)
FUZZ_PEER_WORLDS.spec ?= catalog client declarations enforcement evolution fields publication rollout
FUZZ_PEER_CMD.go ?= "$(_fuzz_wire_peer)" "$(BUF_DESCRIPTOR_SET)" "$(PROJECT_ROOT)/tests/fixtures"
FUZZ_PEER_DEPS.go ?= $(_fuzz_wire_peer) buf.descriptor-set
FUZZ_PEER_WORLDS.go ?= context_wire encodings fields gateway request_binary request_json

FUZZ_SERVERS ?= rust go
FUZZ_SERVER_CMD.rust ?= "$(FUZZ_OUT_DIR)/examples/release/examples/library-peer"
FUZZ_SERVER_DEPS.rust ?= fuzz.server-rust
FUZZ_SERVER_CMD.go ?= "$(FUZZ_OUT_DIR)/library-peer"
FUZZ_SERVER_DEPS.go ?= fuzz.server-go
FUZZ_CLIENTS ?= ts
FUZZ_CLIENT_CMD.ts ?= $(NODE) "$(EXAMPLES_DIR)/ts-client/src/peer.ts"
FUZZ_CLIENT_DEPS.ts ?= ts.generate ts.build
FUZZ_API ?= $(PROJECT_ROOT)/tests/fixtures/library.pb
# The first random case, or the files of the cases to try instead.
FUZZ_SEED ?= 1
FUZZ_CASES ?=

# A setting, or its value for one target.
_fuzz_get = $(or $($(1).$(2)),$($(1)))
_fuzz_peer_targets = $(or $(FUZZ_PEER_WORLDS.$(1)),$(FUZZ_TARGETS))
_fuzz_goals = $(addprefix $(1).,$(2))
_fuzz_tool = $(FUZZ_OUT_DIR)/target/release/authz-fuzz
_fuzz_wire_dir = $(PROJECT_ROOT)/hack/wire-peer
_fuzz_wire_peer = $(FUZZ_OUT_DIR)/wire-peer
_fuzz_libfuzzer = CARGO_TARGET_DIR="$(FUZZ_OUT_DIR)/libfuzzer" $(FUZZ_CARGO) +$(FUZZ_TOOLCHAIN) fuzz
_fuzz_libfuzzer_flags = --fuzz-dir "$(FUZZ_DIR)" --features libfuzzer
_fuzz_reach = $(FUZZ_OUT_DIR)/reach
_fuzz_cover = $(FUZZ_OUT_DIR)/cover
_fuzz_covered = $(_fuzz_cover)/target/release/authz-fuzz
# The LLVM tools of the compiler, which rustup installs as llvm-tools.
_fuzz_llvm = "$$(rustc +$(FUZZ_TOOLCHAIN) --print target-libdir)/../bin"
_fuzz_cov = $(_fuzz_llvm)/llvm-cov $(1) "$(_fuzz_covered)" -instr-profile="$(_fuzz_cover)/$(2).profdata" \
	-sources "$(PROJECT_ROOT)/src"
_fuzz_report = $(call _fuzz_cov,report,$(1)) -show-branch-summary && \
	$(call _fuzz_cov,show,$(1)) -format=html -show-branches=count -output-dir="$(_fuzz_cover)/$(1)" && \
	printf 'The lines are in %s\n' "$(_fuzz_cover)/$(1)/index.html"
# A directory to remove, which an empty setting must not widen.
_fuzz_dir = $(or $(strip $($(1))),$(error Set $(1) to a directory))

ifeq ($(filter $(FUZZ_ENGINE),$(FUZZ_ENGINES)),)
$(error Unknown engine '$(FUZZ_ENGINE)'. Set FUZZ_ENGINE to one of: $(FUZZ_ENGINES))
endif

##@ Fuzz Targets

.PHONY: fuzz fuzz.build fuzz.seed fuzz.run fuzz.compare
fuzz: fuzz.run ## Fuzz every target with FUZZ_ENGINE for FUZZ_SECONDS each.
fuzz.build: $(call _fuzz_goals,fuzz.build,$(FUZZ_TARGETS)) ## Build every target. Accepts .<target>.
fuzz.seed: $(call _fuzz_goals,fuzz.seed,$(FUZZ_TARGETS)) ## Keep an input for each state transition found. Accepts .<target>.
fuzz.run: $(call _fuzz_goals,fuzz.run,$(FUZZ_TARGETS)) ## Explore the crate and keep new inputs. Accepts .<target>.
fuzz.compare: $(call _fuzz_goals,fuzz.compare,$(FUZZ_TARGETS)) ## Run every kept input on each of FUZZ_PEERS. Accepts .<target>.

.PHONY: fuzz.tool
fuzz.tool:
	@found="$$($(FUZZ_CARGO) $(firstword $(FUZZ_ENGINE_TOOL.$(FUZZ_ENGINE))) --version 2>/dev/null)"; \
	case "$$found " in *" $(lastword $(FUZZ_ENGINE_TOOL.$(FUZZ_ENGINE))) "*) ;; *) \
		printf 'The %s engine needs: cargo install cargo-%s --version %s --locked\n' "$(FUZZ_ENGINE)" \
			$(FUZZ_ENGINE_TOOL.$(FUZZ_ENGINE)) >&2; exit 1;; esac

.PHONY: $(foreach g,fuzz.build fuzz.seed fuzz.run fuzz.compare,$(call _fuzz_goals,$(g),$(FUZZ_TARGETS)))
$(call _fuzz_goals,fuzz.build,$(FUZZ_TARGETS)): fuzz.build.%: fuzz.tool
	$(call FUZZ_ENGINE_BUILD.$(FUZZ_ENGINE),$*)

_fuzz_seed = "$(_fuzz_tool)" seed $(1) "$(FUZZ_CORPUS_DIR)/$(1)" $(call _fuzz_get,FUZZ_SEEDS,$(1)) \
	$(call _fuzz_get,FUZZ_JOBS,$(1))

$(call _fuzz_goals,fuzz.seed,$(FUZZ_TARGETS)): fuzz.seed.%: fuzz.cli
	@$(call _fuzz_seed,$*)

$(call _fuzz_goals,fuzz.run,$(FUZZ_TARGETS)): fuzz.run.%: fuzz.build.% | fuzz.cli $(FUZZ_CORPUS_DIR)/% $(FUZZ_OUT_DIR)/findings/%
	$(call FUZZ_ENGINE_RUN.$(FUZZ_ENGINE),$*)
	@found="$$(find "$(FUZZ_OUT_DIR)/findings/$*" -type f)"; \
	test -z "$$found" || { printf 'These inputs fail:\n%s\n' "$$found" >&2; exit 1; }

# One goal for each target and peer, so that -j runs them side by side.
define _fuzz_peer_rules
.PHONY: $(call _fuzz_goals,fuzz.compare,$(addsuffix .$(1),$(call _fuzz_peer_targets,$(1))))
$(call _fuzz_goals,fuzz.compare,$(call _fuzz_peer_targets,$(1))): fuzz.compare.%: fuzz.compare.%.$(1)
$(call _fuzz_goals,fuzz.compare,$(addsuffix .$(1),$(call _fuzz_peer_targets,$(1)))): fuzz.compare.%.$(1): $(FUZZ_PEER_DEPS.$(1)) | fuzz.cli $(FUZZ_CORPUS_DIR)/%
	@"$(_fuzz_tool)" compare $$* --random $$(call _fuzz_get,FUZZ_RANDOM,$$*) "$(FUZZ_CORPUS_DIR)/$$*" -- $(FUZZ_PEER_CMD.$(1))
endef
$(foreach p,$(FUZZ_PEERS),$(eval $(call _fuzz_peer_rules,$(p))))

# The public API as rustdoc lists it.
_fuzz_api = $(FUZZ_OUT_DIR)/api/doc/authz.json

.PHONY: fuzz.roster
fuzz.roster: fuzz.cli $(FUZZ_PEER_DEPS.lean) | $(addprefix $(FUZZ_CORPUS_DIR)/,$(FUZZ_TARGETS)) ## Require a call of every public function, on both sides.
	@CARGO_TARGET_DIR="$(FUZZ_OUT_DIR)/api" $(FUZZ_CARGO) +$(FUZZ_TOOLCHAIN) rustdoc --quiet --lib $(FUZZ_CARGO_FLAGS) \
		--manifest-path "$(PROJECT_ROOT)/Cargo.toml" -- -Zunstable-options --output-format json
	@"$(_fuzz_tool)" roster "$(_fuzz_api)" --random $(FUZZ_RANDOM) "$(FUZZ_CORPUS_DIR)" -- $(FUZZ_PEER_CMD.lean)

_fuzz_servers = $(FUZZ_SERVERS:%=fuzz.behavior.server.%)
_fuzz_clients = $(FUZZ_CLIENTS:%=fuzz.behavior.client.%)
_fuzz_pairs = $(foreach s,$(FUZZ_SERVERS),$(FUZZ_CLIENTS:%=fuzz.behavior.both.$(s).%))
_fuzz_behave = "$(_fuzz_tool)" behave $(1) "$(FUZZ_API)" "$(FUZZ_OUT_DIR)/behavior/$(2)" \
	--seed $(FUZZ_SEED) --seconds $(FUZZ_SECONDS) $(FUZZ_CASES) --

.PHONY: fuzz.behavior $(_fuzz_servers) $(_fuzz_clients) $(_fuzz_pairs)
fuzz.behavior: $(_fuzz_servers) $(_fuzz_clients) $(_fuzz_pairs) ## Try the servers and clients under examples/ by what they do. Accepts .server.<name>, .client.<name> and .both.<server>.<client>.

# $(1) is the goal, $(2) what it tries, $(3) what to build and $(4) what to run.
define _fuzz_behavior_rule
$(1): $(3) | fuzz.cli
	@$(call _fuzz_behave,$(2),$(1:fuzz.behavior.%=%)) $(4)
endef
$(foreach s,$(FUZZ_SERVERS),$(eval $(call _fuzz_behavior_rule,fuzz.behavior.server.$(s),server,$(FUZZ_SERVER_DEPS.$(s)),$(FUZZ_SERVER_CMD.$(s)))))
$(foreach c,$(FUZZ_CLIENTS),$(eval $(call _fuzz_behavior_rule,fuzz.behavior.client.$(c),client,$(FUZZ_CLIENT_DEPS.$(c)),$(FUZZ_CLIENT_CMD.$(c)))))
$(foreach s,$(FUZZ_SERVERS),$(foreach c,$(FUZZ_CLIENTS),$(eval $(call _fuzz_behavior_rule,fuzz.behavior.both.$(s).$(c),both,$(FUZZ_SERVER_DEPS.$(s)) $(FUZZ_CLIENT_DEPS.$(c)),$(FUZZ_SERVER_CMD.$(s)) -- $(FUZZ_CLIENT_CMD.$(c))))))

.PHONY: fuzz.server-rust fuzz.server-go
fuzz.server-rust: $(_examples_rust)
	@CARGO_TARGET_DIR="$(FUZZ_OUT_DIR)/examples" $(FUZZ_CARGO) build --release --quiet $(FUZZ_CARGO_FLAGS) \
		--manifest-path "$(EXAMPLES_DIR)/rust-server/Cargo.toml" --example library-peer
fuzz.server-go: $(_examples_go)/internal/gen/.stamp
	@$(GO) build -C "$(_examples_go)" -o "$(FUZZ_OUT_DIR)/library-peer" ./cmd/library-peer

.PHONY: fuzz.check fuzz.traces fuzz.faults
fuzz.check: fuzz.roster fuzz.states fuzz.traces fuzz.faults ## Require traces that reach everything, agree on all sides and show faults.

fuzz.traces: $(call _fuzz_goals,fuzz.traces,$(FUZZ_PEERS)) ## Run the stored traces here and on each peer, within FUZZ_TRACES_BYTES. Accepts .<peer>.

define _fuzz_traces_rules
.PHONY: fuzz.traces.$(1)
fuzz.traces.$(1): $(FUZZ_PEER_DEPS.$(1)) | fuzz.cli
	@"$(_fuzz_tool)" traces "$(FUZZ_TRACES_DIR)" $(FUZZ_TRACES_BYTES) -- $(FUZZ_PEER_CMD.$(1))
endef
$(foreach p,$(FUZZ_PEERS),$(eval $(call _fuzz_traces_rules,$(p))))

# The translation gave the stored values too, so a fault that changes one would
# make the two sides differ. A name that no longer exists fails as well.
fuzz.faults: ## Require the stored traces to show each of FUZZ_FAULTS, in a copy of the crate.
	@test "$$($(FUZZ_CARGO) mutants --version 2>/dev/null)" = "cargo-mutants $(FUZZ_MUTANTS_VERSION)" || { \
		printf 'This needs: cargo install cargo-mutants --version %s --locked\n' "$(FUZZ_MUTANTS_VERSION)" >&2; exit 1; }
	@mkdir -p "$(FUZZ_OUT_DIR)/faults"
	@$(FUZZ_CARGO) mutants --dir "$(PROJECT_ROOT)" --package authz --output "$(FUZZ_OUT_DIR)/faults" --colors never \
		$(foreach f,$(FUZZ_FAULTS),--re '$(f)') -- $(FUZZ_CARGO_FLAGS) --test supplemental stored_traces
	@found="$$(wc -l < "$(FUZZ_OUT_DIR)/faults/mutants.out/caught.txt" | tr -d ' ')"; \
	test "$$found" = $(words $(FUZZ_FAULTS)) || { \
		printf 'FUZZ_FAULTS names %s faults, and %s were shown\n' $(words $(FUZZ_FAULTS)) "$$found" >&2; exit 1; }

.PHONY: fuzz.limits
fuzz.limits: fuzz.cli $(FUZZ_PEER_DEPS.lean) ## Run each documented limit at one below, at and one above, on both sides.
	@"$(_fuzz_tool)" limits -- $(FUZZ_PEER_CMD.lean)

.PHONY: fuzz.states $(call _fuzz_goals,fuzz.states,$(FUZZ_TARGETS))
fuzz.states: $(call _fuzz_goals,fuzz.states,$(FUZZ_TARGETS)) ## Require every declared transition of each world. Accepts .<target>.
$(call _fuzz_goals,fuzz.states,$(FUZZ_TARGETS)): fuzz.states.%: fuzz.cli | $(FUZZ_CORPUS_DIR)/%
	@"$(_fuzz_tool)" states $* --random $(call _fuzz_get,FUZZ_RANDOM,$*) "$(FUZZ_CORPUS_DIR)/$*"

# A world stores no trace for code that another world's traces run, so they take
# turns. The build has counters in the crate and nowhere else.
.PHONY: fuzz.reach-cli
fuzz.reach-cli:
	@CARGO_TARGET_DIR="$(_fuzz_reach)" $(FUZZ_CARGO) +$(FUZZ_TOOLCHAIN) -Z profile-rustflags build --release \
		--config 'profile.release.package.authz.rustflags=["-Cinstrument-coverage"]' --quiet $(FUZZ_CARGO_FLAGS) \
		--manifest-path "$(FUZZ_DIR)/Cargo.toml" --bin authz-fuzz --features reach

.NOTPARALLEL: fuzz.promote
.PHONY: fuzz.promote $(call _fuzz_goals,fuzz.promote,$(FUZZ_TARGETS))
fuzz.promote: $(call _fuzz_goals,fuzz.promote,$(FUZZ_TARGETS)) ## Store a choice of the kept traces for the tests, once the translation agrees. Accepts .<target>.
$(call _fuzz_goals,fuzz.promote,$(FUZZ_TARGETS)): fuzz.promote.%: fuzz.reach-cli $(FUZZ_PEER_DEPS.lean) | $(FUZZ_CORPUS_DIR)/%
	@LLVM_PROFILE_FILE=/dev/null "$(_fuzz_reach)/release/authz-fuzz" promote $* "$(FUZZ_TRACES_DIR)/$*" "$(FUZZ_CORPUS_DIR)/$*" -- $(FUZZ_PEER_CMD.lean)

# The corpus as it was moves aside, so a reduction never loses an input.
.PHONY: fuzz.minimize $(call _fuzz_goals,fuzz.minimize,$(FUZZ_TARGETS))
fuzz.minimize: $(call _fuzz_goals,fuzz.minimize,$(FUZZ_TARGETS)) ## Set aside kept inputs that add no coverage. Accepts .<target>.
$(call _fuzz_goals,fuzz.minimize,$(FUZZ_TARGETS)): fuzz.minimize.%: fuzz.build.% fuzz.cli | $(FUZZ_CORPUS_DIR)/%
	@mkdir -p "$(FUZZ_OUT_DIR)/minimized/$*" "$(FUZZ_OUT_DIR)/replaced"
	$(or $(call FUZZ_ENGINE_MERGE.$(FUZZ_ENGINE),$*,$(FUZZ_OUT_DIR)/minimized/$*),$(error Use FUZZ_ENGINE=libfuzzer))
	@old="$(FUZZ_OUT_DIR)/replaced/$*.$$(date +%Y%m%dT%H%M%S)"; \
	mv "$(FUZZ_CORPUS_DIR)/$*" "$$old" && mv "$(FUZZ_OUT_DIR)/minimized/$*" "$(FUZZ_CORPUS_DIR)/$*" && \
	printf 'The inputs as they were are in %s\n' "$$old"
	@$(call _fuzz_seed,$*)

.PHONY: fuzz.shrink $(call _fuzz_goals,fuzz.shrink,$(FUZZ_TARGETS))
fuzz.shrink: ## Reduce one failing input, FUZZ_INPUT. Needs .<target>.
	$(error Name the target of the input: fuzz.shrink.<target> FUZZ_INPUT=<file>)
$(call _fuzz_goals,fuzz.shrink,$(FUZZ_TARGETS)): fuzz.shrink.%: fuzz.cli $(if $(FUZZ_PEER),$(FUZZ_PEER_DEPS.$(FUZZ_PEER)))
	@"$(_fuzz_tool)" shrink $* "$(or $(FUZZ_INPUT),$(error Set FUZZ_INPUT to the failing input))" "$(FUZZ_INPUT).small" \
		$(if $(FUZZ_PEER),-- $(or $(FUZZ_PEER_CMD.$(FUZZ_PEER)),$(error Unknown peer '$(FUZZ_PEER)')))

# Coverage of the crate alone, by the corpus and the random traces.
.PHONY: fuzz.cover $(call _fuzz_goals,fuzz.cover,$(FUZZ_TARGETS)) fuzz.cover-cli
fuzz.cover: $(FUZZ_TARGETS:%=$(_fuzz_cover)/%.profdata) ## Report what of src/ the kept inputs cover. Accepts .<target>.
	@$(_fuzz_llvm)/llvm-profdata merge -sparse $(^:%="%") -o "$(_fuzz_cover)/all.profdata"
	@$(call _fuzz_report,all)
$(call _fuzz_goals,fuzz.cover,$(FUZZ_TARGETS)): fuzz.cover.%: $(_fuzz_cover)/%.profdata
	@$(call _fuzz_report,$*)

fuzz.cover-cli: fuzz.cli
	@RUSTFLAGS="-C instrument-coverage -Z coverage-options=condition" CARGO_TARGET_DIR="$(_fuzz_cover)/target" \
		$(FUZZ_CARGO) +$(FUZZ_TOOLCHAIN) build --release --quiet $(FUZZ_CARGO_FLAGS) \
		--manifest-path "$(FUZZ_DIR)/Cargo.toml" --bin authz-fuzz

$(FUZZ_TARGETS:%=$(_fuzz_cover)/%.profdata): $(_fuzz_cover)/%.profdata: fuzz.cover-cli | $(FUZZ_CORPUS_DIR)/%
	@LLVM_PROFILE_FILE="$(_fuzz_cover)/$*.profraw" "$(_fuzz_covered)" run $* \
		--random $(call _fuzz_get,FUZZ_RANDOM,$*) "$(FUZZ_CORPUS_DIR)/$*"
	@$(_fuzz_llvm)/llvm-profdata merge -sparse "$(_fuzz_cover)/$*.profraw" -o "$@"

$(_fuzz_wire_peer): $(wildcard $(_fuzz_wire_dir)/*.go $(_fuzz_wire_dir)/go.*)
	@$(GO) build -C "$(_fuzz_wire_dir)" -o "$@" .

# Its tests read the context messages from there.
$(addprefix $(GO_TARGET_PREFIX),test.hack.wire-peer cover.hack.wire-peer): buf.descriptor-set

.PHONY: fuzz.cli
fuzz.cli:
	@CARGO_TARGET_DIR="$(FUZZ_OUT_DIR)/target" $(FUZZ_CARGO) build --release --quiet $(FUZZ_CARGO_FLAGS) \
		--manifest-path "$(FUZZ_DIR)/Cargo.toml" --bin authz-fuzz

$(addprefix $(FUZZ_CORPUS_DIR)/,$(FUZZ_TARGETS)): | fuzz.cli
	@$(call _fuzz_seed,$(@F))

$(addprefix $(FUZZ_OUT_DIR)/findings/,$(FUZZ_TARGETS)):
	@mkdir -p "$@"

.PHONY: fuzz.targets fuzz.engines fuzz.peers
fuzz.targets: ## List the targets with the number of inputs kept for each.
	@$(foreach t,$(FUZZ_TARGETS),printf '%-16s %s inputs\n' "$(t)" \
		"$$(find "$(FUZZ_CORPUS_DIR)/$(t)" -type f 2>/dev/null | wc -l | tr -d ' ')";)
fuzz.engines: ## List the engines. FUZZ_ENGINE selects one.
	@$(foreach e,$(FUZZ_ENGINES),printf '%s%-12s cargo-%s\n' "$(if $(filter $(e),$(FUZZ_ENGINE)),* ,  )" "$(e)" \
		"$(FUZZ_ENGINE_TOOL.$(e))";)
fuzz.peers: ## List the implementations that traces are compared with.
	@$(foreach p,$(FUZZ_PEERS),printf '%-12s %s\n' "$(p)" "$(call _fuzz_peer_targets,$(p))";)

.PHONY: fuzz.mostlyclean fuzz.clean fuzz.distclean
fuzz.mostlyclean: ## Remove the inputs of past failures.
	@rm -rf "$(call _fuzz_dir,FUZZ_OUT_DIR)/findings"

fuzz.clean: ## Remove fuzz builds and the inputs of past failures. Kept inputs stay.
	@rm -rf "$(call _fuzz_dir,FUZZ_OUT_DIR)"

fuzz.distclean: fuzz.clean ## Also remove the inputs that campaigns kept.
	@rm -rf "$(call _fuzz_dir,FUZZ_CORPUS_DIR)"
