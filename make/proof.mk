# make/proof.mk: clean Rust -> Charon LLBC -> Aeneas Lean extraction,
# Lake builds and closed kernel-reduction checks. GNU Make owns caching,
# freshness, validation and orchestration; no ad hoc shell scripts are used.
# The pinned translators and their checks are in make/toolchain.mk, and the
# kernels that can run the closed checks in make/kernel.mk.

PROOF_DIR ?= $(PROJECT_ROOT)/proof
PROOF_LAKE_DIR ?= $(PROOF_DIR)/.lake
PROOF_TRANSLATION ?= $(PROOF_LAKE_DIR)/translation
PROOF_GENERATED ?= $(PROOF_TRANSLATION)/Generated.lean
LEAN ?= lake
PROOF_CARGO_OFFLINE ?= true
# A string literal is a list of its bytes, and Lean descends once for each. The
# longest one holds the names of all variants of the largest derived `Debug`.
PROOF_RECURSION_DEPTH ?= 4096

# Include dotfiles and hidden subtrees. Only descend through real directories,
# since a symlink can lead back to an ancestor.
_proof_rust_tree = $(foreach path,$(filter-out $1/. $1/..,$(wildcard $1/* $1/.*)),\
	$(if $(filter $(path),$(realpath $(path))),\
		$(if $(wildcard $(path)/.),$(call _proof_rust_tree,$(path)),$(filter %.rs,$(path)))))
PROOF_RUST_SOURCES = $(sort $(call _proof_rust_tree,$(realpath $(PROJECT_ROOT))/src))
PROOF_EXTRACT_INPUTS = \
	$(PROJECT_ROOT)/Cargo.toml $(PROJECT_ROOT)/Cargo.lock \
	$(PROOF_RUST_SOURCES) \
	$(PROOF_DIR)/inputs.py $(PROOF_DIR)/layouts.rs \
	$(AENEAS) $(CHARON) $(CHARON_DRIVER) \
	$(TOOLCHAIN_AENEAS_DIR)/charon-pin $(TOOLCHAIN_AENEAS_DIR)/flake.lock \
	$(TOOLCHAIN_PATCH_FILES)

PROOF_LAKE_FLAGS ?= -R --no-cache --rehash --wfail
PROOF_ENV ?= CI=1 MATHLIB_NO_CACHE_ON_UPDATE=1 LEAN_NUM_THREADS=1
PROOF_ROOTS = $(sort $(basename $(notdir $(wildcard $(PROOF_DIR)/AuthzProof/*.lean))))
PROOF_TARGETS ?= Generated AuthzProof Suite Suite.Catalog Suite.Etag $(addprefix AuthzProof.,$(PROOF_ROOTS))

PROOF_CHECK_DIR ?= $(PROOF_LAKE_DIR)/checks/$(KERNEL)
PROOF_CHECK_SUPPORT := ContextWireCheck
PROOF_SUPPORT_OLEANS := $(addprefix $(PROOF_CHECK_DIR)/support/,$(addsuffix .olean,$(PROOF_CHECK_SUPPORT)))
PROOF_CHECKS ?= PolicyPartsCheck PublicSurfaceCheck ServerFlowCheck OfferCheck RootCheck ClientDescriptorsCheck GatewayCheck EvolutionCheck ReuseCheck ListWidgetsCheck PublicationCheck DescriptorCheck \
	ClientHistoryCheck ContextWireCheck GroupStackCheck SuiteCatalogCheck \
	SuiteEtagCheck SuiteReadCheck ProjectionCheck NameBoundaryCheck GetWidget ListWidgets \
	ArchetypeCoreCheck ArchetypeCustomCheck ArchetypeBatchCheck ArchetypeOpsCheck PartialBatchCheck WellKnownCheck JsonCheck ReplyCheck PublicValuesCheck \
	WalkthroughCheck RejectedReplyCheck RefusalsCheck SessionCheck HandlerPolicyCheck ManifestCheck
PROOF_CHECK_STAMPS := $(addprefix $(PROOF_CHECK_DIR)/stamps/,$(addsuffix .done,$(PROOF_CHECKS)))
# Every kernel reads the libraries the standard one built. A check adds only
# the support modules compiled for its own kernel. Lake's environment also names
# the shared libraries of the standard toolchain, and a program that inherits
# those runs the standard kernel whatever its own. proof.kernel asks the program.
PROOF_CHECK_ENV = LEAN_PATH="$(PROOF_CHECK_DIR)/support:$$(lean --print-prefix)/lib/lean:$${LEAN_PATH:-}" $(LEAN) --no-cache env \
	env -u DYLD_LIBRARY_PATH -u LD_LIBRARY_PATH
# A check depends on what it can import, so editing one check or law does not
# discard the others. Lake builds these modules before any check starts.
# Share one discovery pass across the support module and all check stamps.
PROOF_CHECK_DEPS = $(eval PROOF_CHECK_DEPS := $(_proof_check_inputs))$(PROOF_CHECK_DEPS)
_proof_check_inputs = $(PROOF_DIR)/Suite.lean $(wildcard $(PROOF_DIR)/Suite/*.lean) \
	$(addprefix $(PROOF_DIR)/AuthzProof/,KernelReduction.lean ComputationAudit.lean ArchetypeSummary.lean) \
	$(wildcard $(PROJECT_ROOT)/tests/fixtures/*.pb)

##@ Proof Targets

# Defer discovery to the consuming target, including indirect dependencies.
.SECONDEXPANSION:
$(PROOF_GENERATED): $$(PROOF_EXTRACT_INPUTS) | toolchain.check
	@set -euo pipefail; \
	cd "$(PROJECT_ROOT)"; \
	export RUSTUP_TOOLCHAIN="$(PROOF_RUST_TOOLCHAIN)" RUSTUP_AUTO_INSTALL=0 RUSTUP_NO_UPDATE_CHECK=1; \
	if [ "$(PROOF_CARGO_OFFLINE)" = true ]; then export CARGO_NET_OFFLINE=true; else unset CARGO_NET_OFFLINE; fi; \
	if env | grep -Eq '^(RUSTFLAGS|RUSTC[^=]*|CARGO_(ENCODED_RUSTFLAGS|PROFILE_[^=]+|BUILD_[^=]+|TARGET_[^=]+_RUSTFLAGS)|CHARON_TOOLCHAIN_IS_IN_PATH|MIRI_SYSROOT)='; then \
		printf 'Remove compiler, profile and sysroot overrides before extracting\n' >&2; exit 1; \
	fi; \
	out="$(PROOF_TRANSLATION)"; \
	mkdir -p "$(PROOF_LAKE_DIR)"; \
	tmp="$(PROOF_LAKE_DIR)/translation.tmp.$$$$"; \
	rm -rf "$$tmp"; mkdir "$$tmp"; \
	trap 'rm -rf "$$tmp"' EXIT; \
	sysroot="$$(MIRI_SYSROOT="$$tmp/sysroot" rustup run "$(PROOF_RUST_TOOLCHAIN)" cargo miri setup --target "$(PROOF_TARGET)" --print-sysroot)"; \
	test "$$sysroot" -ef "$$tmp/sysroot"; \
	test -d "$$sysroot/lib/rustlib/$(PROOF_TARGET)/lib"; \
	printf '%s\n' "$$(rustup run "$(PROOF_RUST_TOOLCHAIN)" rustc -vV)" "profile: dev; target: $(PROOF_TARGET); sysroot: $$sysroot"; \
	shasum -a 256 "$(CHARON)" "$(CHARON_DRIVER)" "$(AENEAS)" \
		"$$sysroot/lib/rustlib/$(PROOF_TARGET)/.rustc-build-sysroot-hash"; \
	export CARGO_ENCODED_RUSTFLAGS=''; \
	CARGO_TARGET_DIR="$$tmp/ordinary" cargo build --locked --offline --lib --profile dev \
		--target "$(PROOF_TARGET)" -v --message-format=json-render-diagnostics >"$$tmp/cargo.jsonl"; \
	metadata="$$(jq -ser '[.[] | select(.reason == "compiler-artifact" and .target.name == "authz") \
		| .filenames[] | select(endswith(".rmeta"))] | unique \
		| if length == 1 then .[0] else error("Expected one authz rmeta") end' "$$tmp/cargo.jsonl")"; \
	rustc --crate-type lib --edition 2024 --emit metadata --target "$(PROOF_TARGET)" \
		--extern "authz=$$metadata" --out-dir "$$tmp" proof/layouts.rs; \
	export CARGO_TARGET_DIR="$$tmp/target"; \
	"$(CHARON)" cargo --sysroot "$$sysroot" --preset aeneas --error-on-warnings \
		--no-dedup-serialized-ast --dest-file "$$tmp/authz.llbc" -- \
		--locked --offline --lib --target "$(PROOF_TARGET)" --profile dev -v; \
	jq -e --arg target "$(PROOF_TARGET)" '.has_errors == false and .charon_version == "$(CHARON_VERSION)" and .translated.crate_name == "authz" and .translated.preset == "Aeneas" and [.translated.target_information[].key] == [$$target] and (.translated.target_information[0].value | .target_pointer_size == 8 and .is_little_endian and .panic_strategy == "Unwind") and .translated.runtime_checks == {overflow_checks: true, ub_checks: true, contract_checks: false}' "$$tmp/authz.llbc" >/dev/null || { printf 'Incomplete or mismatched LLBC\n' >&2; exit 1; }; \
	"$(AENEAS)" -backend lean -lean-bounded -sequential -emit-json -print-error-emitters \
		-max-recdepth $(PROOF_RECURSION_DEPTH) -warnings-as-errors -dest "$$tmp" "$$tmp/authz.llbc"; \
	test -s "$$tmp/Authz.lean"; \
	if awk '/^[[:space:]]*(axiom|opaque|sorry|noncomputable section|partial_fixpoint)([[:space:]]|$$)/ {print; bad=1} END {exit bad}' "$$tmp/Authz.lean"; then :; else \
		printf 'Unresolved definitions in translation\n' >&2; exit 1; \
	fi; \
	python3 proof/inputs.py "$$tmp"; \
	mv "$$tmp/Authz.lean" "$$tmp/Generated.lean"; \
	rm -rf "$$out"; \
	mv "$$tmp" "$$out"; \
	trap - EXIT; \
	touch "$$out/Generated.lean"; \
	printf 'extracted %s\n' "$$out/Generated.lean"

.PHONY: extract
extract: $(PROOF_GENERATED) ## Generate a fresh Lean translation from the pinned Rust.

.PHONY: proof proof.build proof.audit proof.paranoid
proof: proof.build ## Build the full Lake proof project with warnings as errors.
proof.build: $(PROOF_GENERATED)
	cd "$(PROOF_DIR)" && $(PROOF_ENV) $(LEAN) $(PROOF_LAKE_FLAGS) build $(PROOF_TARGETS)

proof.audit: $(PROOF_GENERATED) | proof.build ## Check transitive axiom/computation dependencies.
	cd "$(PROOF_DIR)" && $(PROOF_ENV) $(LEAN) --no-cache env lean Check.lean

# External multi-kernel replay via Lean's bundled leanexport + lake check --paranoid
# (leanchecker-paranoid, lean4lean, nanoda_bin, con-leche, con-ron, and default kernel).
# Each entry in PROOF_PARANOID_GROUPS has the form Module:Decl1,Decl2,...
PROOF_PARANOID_GROUPS ?= \
	AuthzProof.FreshnessComplete:AuthzProof.FreshnessLaws.source_current,AuthzProof.FreshnessLaws.source_current_at \
	AuthzProof.CanonicalExact:AuthzProof.Canonical.etag_exact \
	AuthzProof.JsonOverflow:AuthzProof.JsonOverflow.overflows_exact \
	AuthzProof.GrantVisibility:AuthzProof.Grants.visible_prefixes \
	AuthzProof.PrivateChange:AuthzProof.PrivateChange.private_unseen \
	AuthzProof.PhasedBatch:AuthzProof.PhasedBatch.resolve_batch \
	AuthzProof.DisclosureUnlisted:AuthzProof.DisclosureUnlisted.tells_lockstep_answers \
	AuthzProof.DisclosureUnshown:AuthzProof.DisclosureUnshown.unshown_tally_concealed,AuthzProof.DisclosureUnshown.unshown_tally_disclosing

proof.paranoid: $(PROOF_GENERATED) | proof.build ## Export flagship theorem groups and replay through all 6 bundled kernels.
	@set -euo pipefail; \
	cd "$(PROOF_DIR)"; \
	prefix="$$(lean --print-prefix)"; \
	export_file="$(PROOF_LAKE_DIR)/paranoid.ndjson"; \
	err_file="$(PROOF_LAKE_DIR)/paranoid.err"; \
	rm -f "$$export_file" "$$err_file"; \
	trap 'rm -f "$$export_file" "$$err_file"' EXIT; \
	ulimit -s 65520 2>/dev/null || true; \
	sandbox_flag=""; \
	if ! command -v bwrap >/dev/null 2>&1; then sandbox_flag="--inadvisably-no-sandbox"; fi; \
	for spec in $(PROOF_PARANOID_GROUPS); do \
		mod="$${spec%%:*}"; \
		decls="$$(printf '%s' "$${spec#*:}" | tr ',' ' ')"; \
		printf 'paranoid replay: %s (%s)\n' "$$mod" "$$decls"; \
		$(PROOF_ENV) $(LEAN) --no-cache env "$$prefix/bin/leanexport" "$$mod" -- $$decls >"$$export_file" 2>"$$err_file"; \
		if [ -s "$$err_file" ]; then cat "$$err_file" >&2; exit 1; fi; \
		if [ "$$(wc -l < "$$export_file")" -lt 10 ]; then \
			printf 'leanexport produced empty export for %s\n' "$$mod" >&2; exit 1; \
		fi; \
		$(PROOF_ENV) RUST_MIN_STACK=268435456 $(LEAN) check --from-export="$$export_file" --paranoid $$sandbox_flag; \
	done

.PHONY: proof.kernel
proof.kernel: | $(KERNEL_READY) proof.build ## Show which Lean commit the checks run on for KERNEL.
	@set -euo pipefail; \
	cd "$(PROOF_DIR)"; \
	loaded="$$($(PROOF_CHECK_ENV) "$(KERNEL_LEAN)" --githash)"; \
	built="$(if $(filter standard,$(KERNEL)),,$$(cat "$(call _kernel_commit,$(KERNEL))"))"; \
	test "$$loaded" = "$${built:-$$loaded}" || { \
		printf 'The %s program loaded the kernel of Lean commit %s\n' "$(KERNEL)" "$$loaded" >&2; exit 1; }; \
	printf 'checks run on the %s kernel, Lean commit %s\n' "$(KERNEL)" "$$loaded"

$(PROOF_CHECK_DIR)/support/ContextWireCheck.olean: $(PROOF_DIR)/ContextWireCheck.lean $$(PROOF_CHECK_DEPS) | $(PROOF_CHECK_DIR)/support proof.kernel
	cd "$(PROOF_DIR)" && $(PROOF_CHECK_ENV) "$(KERNEL_LEAN)" -o "$@" "ContextWireCheck.lean"

$(PROOF_CHECK_DIR)/support $(PROOF_CHECK_DIR)/stamps $(PROOF_CHECK_DIR)/logs:
	@mkdir -p "$@"

$(PROOF_CHECK_DIR)/stamps/%.done: $(PROOF_DIR)/%.lean $(PROOF_SUPPORT_OLEANS) $(PROOF_GENERATED) $$(PROOF_CHECK_DEPS) | $(PROOF_CHECK_DIR)/stamps $(PROOF_CHECK_DIR)/logs proof.kernel
	@set -euo pipefail; \
	log="$(PROOF_CHECK_DIR)/logs/$*.out"; \
	time_log="$(PROOF_CHECK_DIR)/logs/$*.time"; \
	cd "$(PROOF_DIR)"; \
	$(PROOF_CHECK_ENV) /usr/bin/time -l "$(KERNEL_LEAN)" -s 262144 "$*.lean" >"$$log" 2>"$$time_log"; \
	awk '/ real /{s=$$1} /maximum resident/{m=$$1} END {printf "check %s passed on the %s kernel in %s s and %.1f GB\n", c, k, s, m/2^30}' \
		c="$*" k="$(KERNEL)" "$$time_log"; \
	touch "$@"

.PHONY: proof.checks reduce proof.reduce
proof.checks: $(PROOF_CHECK_STAMPS) ## Run closed whole-result kernel-reduction checks on KERNEL.
reduce: proof.checks
proof.reduce: proof.checks

# Each size is one reduction in a process of its own, named <workload>.<size>
# after a workload in proof/Sizes.lean. The defaults finish on every kernel. To
# try others: gmake proof.sizes KERNEL=evaluator PROOF_SIZES='text.4194304'
PROOF_SIZES ?= text.4096 record.1000 numbers.1000 objects.500 note.1000 summary.1000 \
	batch.20 bindings.100 contexts.20
PROOF_SIZE_STACK ?= 4194304
_proof_sizes := $(addprefix proof.size.,$(PROOF_SIZES))

.PHONY: proof.sizes $(_proof_sizes)
proof.sizes: $(_proof_sizes) ## Reduce inputs of the sizes in PROOF_SIZES on KERNEL and print the cost of each.
$(_proof_sizes): proof.size.%: $(PROOF_GENERATED) | $(PROOF_CHECK_DIR)/logs proof.kernel
	@set -euo pipefail; \
	log="$(PROOF_CHECK_DIR)/logs/size.$*.out"; \
	time_log="$(PROOF_CHECK_DIR)/logs/size.$*.time"; \
	cd "$(PROOF_DIR)"; \
	SIZE="$*" $(PROOF_CHECK_ENV) /usr/bin/time -l "$(KERNEL_LEAN)" -s "$(PROOF_SIZE_STACK)" Sizes.lean >"$$log" 2>"$$time_log" || { \
		cat "$$log" "$$time_log" >&2; exit 1; \
	}; \
	awk '/ real /{s=$$1} /maximum resident/{m=$$1} END {printf "size %s reduced on the %s kernel in %s s and %.1f GB\n", c, k, s, m/2^30}' \
		c="$*" k="$(KERNEL)" "$$time_log"

# The translation as a program, for modules that compare it with the crate. It
# reads traces on standard input and needs no proof to build.
PROOF_REPLAY ?= $(PROOF_LAKE_DIR)/build/bin/replay
_proof_replay_inputs = $(wildcard $(PROOF_DIR)/Replay/*.lean $(TOOLCHAIN_AENEAS_DIR)/backends/lean/Aeneas/Bounded/*.lean)
$(PROOF_REPLAY): $(PROOF_GENERATED) $(PROOF_DIR)/lakefile.lean $(PROOF_DIR)/Replay.lean \
	$$(_proof_replay_inputs)
	cd "$(PROOF_DIR)" && $(PROOF_ENV) $(LEAN) $(PROOF_LAKE_FLAGS) build replay
	@touch "$@"

.PHONY: proof.clean proof.mostlyclean proof.distclean
proof.mostlyclean: ## Remove proof build outputs but retain Lake packages.
	@rm -rf "$(PROOF_LAKE_DIR)/checks" "$(PROOF_LAKE_DIR)/build"

proof.clean: proof.mostlyclean ## Remove generated translation and proof outputs.
	@rm -rf "$(PROOF_TRANSLATION)" "$(PROOF_LAKE_DIR)"/translation.tmp.*

proof.distclean: proof.clean ## Remove all Lake state, including downloaded packages.
	@rm -rf "$(PROOF_LAKE_DIR)"
