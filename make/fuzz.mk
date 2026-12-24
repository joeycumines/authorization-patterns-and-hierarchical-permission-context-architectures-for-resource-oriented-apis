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
# To add a target, add its world and its file. To add an engine, add a feature
# of its name to fuzz/Cargo.toml, its name to FUZZ_ENGINES, and here or in
# project.mk, where $(1) is the target:
#
#   FUZZ_ENGINE_TOOL.<name>   the cargo subcommand it needs, and its version
#   FUZZ_ENGINE_BUILD.<name>  the command that builds a target
#   FUZZ_ENGINE_RUN.<name>    the command that explores one
#
# To add a peer, add its name to FUZZ_PEERS, and:
#
#   FUZZ_PEER_CMD.<name>      a command that reads calls, one on each line, and
#                             answers each with `= value` or `! reason`
#   FUZZ_PEER_DEPS.<name>     the files to build before it runs
#   FUZZ_PEER_WORLDS.<name>   the targets it implements, by default all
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

# The traces that the tests replay, and the size they may reach together.
FUZZ_TRACES_DIR ?= $(PROJECT_ROOT)/tests/supplemental/traces
FUZZ_TRACES_BYTES ?= 4000000

# Engines need a nightly compiler. This is the one the translation is pinned to.
FUZZ_TOOLCHAIN ?= $(PROOF_RUST_TOOLCHAIN)
FUZZ_CARGO ?= cargo
FUZZ_CARGO_FLAGS ?= --locked --offline

FUZZ_ENGINE ?= libfuzzer
FUZZ_ENGINES ?= libfuzzer
FUZZ_SECONDS ?= 60
FUZZ_JOBS ?= 1
FUZZ_ARGS ?=
# Inputs that the search for seeds tries, which is the same search each time.
FUZZ_SEEDS ?= 100000

FUZZ_PEERS ?= lean
# Reproducible random traces to run besides the corpus.
FUZZ_RANDOM ?= 200

FUZZ_ENGINE_TOOL.libfuzzer ?= fuzz 0.13.2
FUZZ_ENGINE_BUILD.libfuzzer ?= $(_fuzz_libfuzzer) build $(_fuzz_libfuzzer_flags) $(1)
FUZZ_ENGINE_RUN.libfuzzer ?= $(_fuzz_libfuzzer) run $(_fuzz_libfuzzer_flags) $(1) "$(FUZZ_CORPUS_DIR)/$(1)" -- \
	-artifact_prefix="$(FUZZ_OUT_DIR)/findings/$(1)/" -max_total_time=$(call _fuzz_get,FUZZ_SECONDS,$(1)) \
	-fork=$(call _fuzz_get,FUZZ_JOBS,$(1)) -max_len=8192 -timeout=20 $(call _fuzz_get,FUZZ_ARGS,$(1))

FUZZ_PEER_CMD.lean ?= "$(PROOF_REPLAY)" "$(PROJECT_ROOT)/tests/fixtures"
FUZZ_PEER_DEPS.lean ?= $(PROOF_REPLAY)

# A setting, or its value for one target.
_fuzz_get = $(or $($(1).$(2)),$($(1)))
_fuzz_peer_targets = $(or $(FUZZ_PEER_WORLDS.$(1)),$(FUZZ_TARGETS))
_fuzz_goals = $(addprefix $(1).,$(2))
_fuzz_tool = $(FUZZ_OUT_DIR)/target/release/authz-fuzz
_fuzz_libfuzzer = CARGO_TARGET_DIR="$(FUZZ_OUT_DIR)/libfuzzer" $(FUZZ_CARGO) +$(FUZZ_TOOLCHAIN) fuzz
_fuzz_libfuzzer_flags = --fuzz-dir "$(FUZZ_DIR)" --features libfuzzer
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
	test "$${found##* }" = "$(lastword $(FUZZ_ENGINE_TOOL.$(FUZZ_ENGINE)))" || { \
		printf 'The %s engine needs: cargo install cargo-%s --version %s --locked\n' "$(FUZZ_ENGINE)" \
			$(FUZZ_ENGINE_TOOL.$(FUZZ_ENGINE)) >&2; exit 1; }

.PHONY: $(foreach g,fuzz.build fuzz.seed fuzz.run fuzz.compare,$(call _fuzz_goals,$(g),$(FUZZ_TARGETS)))
$(call _fuzz_goals,fuzz.build,$(FUZZ_TARGETS)): fuzz.build.%: fuzz.tool
	$(call FUZZ_ENGINE_BUILD.$(FUZZ_ENGINE),$*)

_fuzz_seed = "$(_fuzz_tool)" seed $(1) "$(FUZZ_CORPUS_DIR)/$(1)" $(call _fuzz_get,FUZZ_SEEDS,$(1)) \
	$(call _fuzz_get,FUZZ_JOBS,$(1))

$(call _fuzz_goals,fuzz.seed,$(FUZZ_TARGETS)): fuzz.seed.%: fuzz.cli
	@$(call _fuzz_seed,$*)

$(call _fuzz_goals,fuzz.run,$(FUZZ_TARGETS)): fuzz.run.%: fuzz.build.% | $(FUZZ_CORPUS_DIR)/% $(FUZZ_OUT_DIR)/findings/%
	$(call FUZZ_ENGINE_RUN.$(FUZZ_ENGINE),$*)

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

.PHONY: fuzz.states $(call _fuzz_goals,fuzz.states,$(FUZZ_TARGETS))
fuzz.states: $(call _fuzz_goals,fuzz.states,$(FUZZ_TARGETS)) ## Require every declared transition of each world. Accepts .<target>.
$(call _fuzz_goals,fuzz.states,$(FUZZ_TARGETS)): fuzz.states.%: fuzz.cli | $(FUZZ_CORPUS_DIR)/%
	@"$(_fuzz_tool)" states $* --random $(call _fuzz_get,FUZZ_RANDOM,$*) "$(FUZZ_CORPUS_DIR)/$*"

.PHONY: fuzz.promote $(call _fuzz_goals,fuzz.promote,$(FUZZ_TARGETS))
fuzz.promote: $(call _fuzz_goals,fuzz.promote,$(FUZZ_TARGETS)) ## Store a choice of the kept traces for the tests, once the translation agrees. Accepts .<target>.
$(call _fuzz_goals,fuzz.promote,$(FUZZ_TARGETS)): fuzz.promote.%: fuzz.cli $(FUZZ_PEER_DEPS.lean) | $(FUZZ_CORPUS_DIR)/%
	@"$(_fuzz_tool)" promote $* "$(FUZZ_TRACES_DIR)/$*" "$(FUZZ_CORPUS_DIR)/$*" -- $(FUZZ_PEER_CMD.lean)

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
