# make/proof.mk: clean Rust -> Charon LLBC -> Aeneas Lean extraction,
# Lake builds and closed kernel-reduction checks. GNU Make owns caching,
# freshness, validation and orchestration; no ad hoc shell scripts are used.

PROOF_DIR ?= $(PROJECT_ROOT)/proof
PROOF_LAKE_DIR ?= $(PROOF_DIR)/.lake
PROOF_TRANSLATION ?= $(PROOF_LAKE_DIR)/translation
PROOF_GENERATED ?= $(PROOF_TRANSLATION)/Generated.lean
LEAN ?= lake

PROOF_RUST_TOOLCHAIN ?= nightly-2026-11-25
PROOF_RUSTC_HASH ?= 739adecd444342128b4ef32cbbd8352856cb1651
PROOF_TARGET ?= aarch64-apple-darwin
PROOF_CARGO_OFFLINE ?= true

TOOLCHAIN_AENEAS_DIR ?= $(PROJECT_ROOT)/toolchain/aeneas
TOOLCHAIN_CHARON_DIR ?= $(PROJECT_ROOT)/toolchain/charon
AENEAS ?= $(TOOLCHAIN_AENEAS_DIR)/bin/aeneas
CHARON ?= $(TOOLCHAIN_CHARON_DIR)/bin/charon
CHARON_DRIVER ?= $(TOOLCHAIN_CHARON_DIR)/bin/charon-driver
PATCHES_DIR ?= $(PROJECT_ROOT)/toolchain/patches

PROOF_RUST_SOURCES := $(shell find "$(PROJECT_ROOT)/src" -type f -name '*.rs' | sort)
PROOF_PATCH_FILES := $(wildcard $(PATCHES_DIR)/*.patch)
PROOF_EXTRACT_INPUTS := \
	$(PROJECT_ROOT)/Cargo.toml $(PROJECT_ROOT)/Cargo.lock \
	$(PROOF_RUST_SOURCES) \
	$(PROOF_DIR)/inputs.py $(PROOF_DIR)/layouts.rs \
	$(AENEAS) $(CHARON) $(CHARON_DRIVER) \
	$(TOOLCHAIN_AENEAS_DIR)/charon-pin $(TOOLCHAIN_AENEAS_DIR)/flake.lock \
	$(PROOF_PATCH_FILES)

PROOF_LAKE_FLAGS ?= -R --no-cache --rehash --wfail
PROOF_ENV ?= CI=1 MATHLIB_NO_CACHE_ON_UPDATE=1 LEAN_NUM_THREADS=1
PROOF_ROOTS := $(sort $(basename $(notdir $(wildcard $(PROOF_DIR)/AuthzProof/*.lean))))
PROOF_TARGETS ?= Generated AuthzProof Suite Suite.Catalog $(addprefix AuthzProof.,$(PROOF_ROOTS))

PROOF_CHECK_DIR ?= $(PROOF_LAKE_DIR)/checks
PROOF_CHECK_SUPPORT := Suite Suite/Schema Suite/Catalog ContextWireCheck
PROOF_SUPPORT_OLEANS := $(addprefix $(PROOF_CHECK_DIR)/support/,$(addsuffix .olean,$(PROOF_CHECK_SUPPORT)))
PROOF_CHECKS ?= ServerFlowCheck ListWidgetsCheck PublicationCheck DescriptorCheck \
	ClientHistoryCheck ContextWireCheck GroupStackCheck SuiteCatalogCheck \
	SuiteEtagCheck SuiteReadCheck NameBoundaryCheck GetWidget ListWidgets \
	ArchetypeCoreCheck ArchetypeCustomCheck ArchetypeBatchCheck ArchetypeOpsCheck \
	WalkthroughCheck
PROOF_CHECK_STAMPS := $(addprefix $(PROOF_CHECK_DIR)/stamps/,$(addsuffix .done,$(PROOF_CHECKS)))
PROOF_CHECK_DEPS := $(wildcard $(PROOF_DIR)/*.lean $(PROOF_DIR)/Suite/*.lean $(PROOF_DIR)/AuthzProof/*.lean) \
	$(wildcard $(PROJECT_ROOT)/tests/fixtures/*.pb)

##@ Proof and Toolchain Targets

.PHONY: toolchain.check toolchain.build toolchain.charon toolchain.aeneas
toolchain.check: ## Verify pinned translator gitlinks, patches and built binaries.
	@set -euo pipefail; \
	cd "$(PROJECT_ROOT)"; \
	aeneas=toolchain/aeneas; \
	charon=toolchain/charon; \
	strip_signature() { sed '$$d' | sed '$$d'; }; \
	same_patch() { \
		[ "$$(git -C "$$1" format-patch -1 --stdout "$$2" | strip_signature)" = \
		  "$$(strip_signature < "$$3")" ]; \
	}; \
	for repo in "$$aeneas" "$$charon"; do \
		test -f "$$repo/.git"; \
		test "$$(git -C "$$repo" rev-parse HEAD)" = "$$(git rev-parse ":$$repo")" || { \
			printf 'Initialize %s at its pinned gitlink\n' "$$repo" >&2; exit 1; }; \
		test -z "$$(git -C "$$repo" status --porcelain)" || { \
			printf 'Unexpected local changes in %s\n' "$$repo" >&2; exit 1; }; \
	done; \
	pin="$$(tail -n 1 "$$aeneas/charon-pin")"; \
	test "$$pin" = "$$(jq -er '.nodes.charon.locked.rev' "$$aeneas/flake.lock")" || { \
		printf 'Charon pin/lock mismatch\n' >&2; exit 1; }; \
	charon_head="$$(git -C "$$charon" rev-parse HEAD)"; \
	git -C "$$charon" merge-base --is-ancestor "$$pin" "$$charon_head"; \
	git -C "$$charon" diff --quiet "$$pin" "$$charon_head" -- . ':!charon/tests' || { \
		printf 'Charon pin/gitlink mismatch\n' >&2; exit 1; }; \
	test "$$(git -C "$$charon" rev-parse "$$pin^")" = "a6031c2cc17e5e9612bcaa7257c715e2d3d49a61" || { \
		printf 'Charon local delta is not on the declared upstream base\n' >&2; exit 1; }; \
	same_patch "$$charon" "$$pin" "toolchain/patches/charon-e9543fedb-borrowed-arrays.patch" || { \
		printf 'Charon local delta differs from toolchain/patches\n' >&2; exit 1; }; \
	test "$$(git -C "$$aeneas" rev-parse HEAD^^^)" = "a0bd042e31e1cbdf12cac376b204619612fd403a" || { \
		printf 'Unexpected Aeneas reduction patch base\n' >&2; exit 1; }; \
	same_patch "$$aeneas" HEAD^^^ "toolchain/patches/aeneas-a0bd042e-lean-bounded.patch" || { \
		printf 'Aeneas local delta differs from toolchain/patches\n' >&2; exit 1; }; \
	same_patch "$$aeneas" HEAD^^ "toolchain/patches/aeneas-reduction-scale.patch" || { \
		printf 'Aeneas reduction delta differs from toolchain/patches\n' >&2; exit 1; }; \
	test "$$(git -C "$$aeneas" rev-parse HEAD^)" = "2e0d312ad2d6d9a2e117da788d29bc75bbd3f60a" || { \
		printf 'Unexpected Aeneas stack reduction patch base\n' >&2; exit 1; }; \
	same_patch "$$aeneas" HEAD^ "toolchain/patches/aeneas-stack-reduction.patch" || { \
		printf 'Aeneas stack reduction delta differs from toolchain/patches\n' >&2; exit 1; }; \
	test "$$(git -C "$$aeneas" rev-parse HEAD)" = "448b26f4234242a0342e598b26e08445af94d5b5" || { \
		printf 'Unexpected Aeneas bounded string patch base\n' >&2; exit 1; }; \
	git -C "$$aeneas" diff --full-index --no-renames HEAD^ HEAD | \
		cmp - toolchain/patches/aeneas-bounded-collections.patch || { \
		printf 'Aeneas bounded string delta differs from toolchain/patches\n' >&2; exit 1; }; \
	test "$$aeneas/src/charon" -ef "$$charon" || { \
		printf 'Link toolchain/aeneas/charon to ../charon\n' >&2; exit 1; }; \
	cmp "$(CHARON)" "$$charon/charon/target/release/charon"; \
	cmp "$(CHARON_DRIVER)" "$$charon/charon/target/release/charon-driver"; \
	cmp "$(AENEAS)" "$$aeneas/src/_build/default/main.exe"; \
	test "$$("$(CHARON)" version)" = "0.1.343 ($$charon_head)" || { \
		printf 'Wrong Charon build\n' >&2; exit 1; }; \
	test "$$("$(CHARON)" toolchain-version)" = "$(PROOF_RUST_TOOLCHAIN)" || { \
		printf 'Wrong Rust toolchain for Charon\n' >&2; exit 1; }; \
	test "$$("$(AENEAS)" -version)" = "aeneas $$(git -C "$$aeneas" describe --always --dirty)" || { \
		printf 'Rebuild Aeneas from this checkout\n' >&2; exit 1; }; \
	compiler="$$(rustup run "$(PROOF_RUST_TOOLCHAIN)" rustc -vV)"; \
	printf '%s\n' "$$compiler" | grep -qx 'commit-hash: $(PROOF_RUSTC_HASH)' || { \
		printf 'Wrong rustc build\n' >&2; exit 1; }; \
	target="$$(printf '%s\n' "$$compiler" | sed -n 's/^host: //p')"; \
	test "$$target" = "$(PROOF_TARGET)" || { \
		printf 'Review the target model before changing targets\n' >&2; exit 1; }; \
	printf '%s\n' '#include <mach/vm_param.h>' \
		'_Static_assert(MACH_VM_MAX_ADDRESS_RAW == 0x00007FFFFE000000ULL, "Review user address limit");' | \
		xcrun clang -arch arm64 -x c -fsyntax-only - || { \
		printf 'Unexpected Darwin user address space\n' >&2; exit 1; }; \
	printf 'toolchain verified: Aeneas %s, Charon %s, Rust %s\n' \
		"$$(git -C "$$aeneas" describe --always)" "$$charon_head" "$(PROOF_RUST_TOOLCHAIN)"

toolchain.charon: ## Rebuild pinned Charon from source.
	cd "$(TOOLCHAIN_CHARON_DIR)/charon" && \
		RUSTUP_TOOLCHAIN="$(PROOF_RUST_TOOLCHAIN)" cargo build --locked --release --bin charon --bin charon-driver && \
		cp target/release/charon target/release/charon-driver ../bin/

toolchain.aeneas: ## Rebuild pinned Aeneas from source using the active opam switch.
	cd "$(TOOLCHAIN_AENEAS_DIR)" && opam exec -- gmake build

toolchain.build: toolchain.charon toolchain.aeneas ## Rebuild both pinned translators.

$(PROOF_GENERATED): $(PROOF_EXTRACT_INPUTS) | toolchain.check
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
	jq -e --arg target "$(PROOF_TARGET)" '.has_errors == false and .charon_version == "0.1.343" and .translated.crate_name == "authz" and .translated.preset == "Aeneas" and [.translated.target_information[].key] == [$$target] and (.translated.target_information[0].value | .target_pointer_size == 8 and .is_little_endian and .panic_strategy == "Unwind") and .translated.runtime_checks == {overflow_checks: true, ub_checks: true, contract_checks: false}' "$$tmp/authz.llbc" >/dev/null || { printf 'Incomplete or mismatched LLBC\n' >&2; exit 1; }; \
	"$(AENEAS)" -backend lean -lean-bounded -sequential -emit-json -print-error-emitters \
		-warnings-as-errors -dest "$$tmp" "$$tmp/authz.llbc"; \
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

.PHONY: proof proof.build proof.audit
proof: proof.build ## Build the full Lake proof project with warnings as errors.
proof.build: $(PROOF_GENERATED)
	cd "$(PROOF_DIR)" && $(PROOF_ENV) $(LEAN) $(PROOF_LAKE_FLAGS) build $(PROOF_TARGETS)

proof.audit: $(PROOF_GENERATED) | proof.build ## Check transitive axiom/computation dependencies.
	cd "$(PROOF_DIR)" && $(PROOF_ENV) $(LEAN) --no-cache env lean Check.lean

$(PROOF_CHECK_DIR)/support/Suite.olean: $(PROOF_DIR)/Suite.lean $(PROOF_GENERATED) $(PROOF_CHECK_DEPS) | $(PROOF_CHECK_DIR)/support/Suite proof.build
	cd "$(PROOF_DIR)" && LEAN_PATH="$(PROOF_CHECK_DIR)/support:$${LEAN_PATH:-}" \
		$(LEAN) --no-cache env lean -o "$@" "Suite.lean"

$(PROOF_CHECK_DIR)/support/Suite/Schema.olean: $(PROOF_DIR)/Suite/Schema.lean \
		$(PROOF_CHECK_DIR)/support/Suite.olean $(PROOF_CHECK_DEPS) | $(PROOF_CHECK_DIR)/support/Suite proof.build
	cd "$(PROOF_DIR)" && LEAN_PATH="$(PROOF_CHECK_DIR)/support:$${LEAN_PATH:-}" \
		$(LEAN) --no-cache env lean -o "$@" "Suite/Schema.lean"

$(PROOF_CHECK_DIR)/support/Suite/Catalog.olean: $(PROOF_DIR)/Suite/Catalog.lean \
		$(PROOF_CHECK_DIR)/support/Suite/Schema.olean $(PROOF_CHECK_DEPS) | $(PROOF_CHECK_DIR)/support/Suite proof.build
	cd "$(PROOF_DIR)" && LEAN_PATH="$(PROOF_CHECK_DIR)/support:$${LEAN_PATH:-}" \
		$(LEAN) --no-cache env lean -o "$@" "Suite/Catalog.lean"

$(PROOF_CHECK_DIR)/support/ContextWireCheck.olean: $(PROOF_DIR)/ContextWireCheck.lean \
		$(PROOF_CHECK_DIR)/support/Suite.olean $(PROOF_CHECK_DEPS) | $(PROOF_CHECK_DIR)/support proof.build
	cd "$(PROOF_DIR)" && LEAN_PATH="$(PROOF_CHECK_DIR)/support:$${LEAN_PATH:-}" \
		$(LEAN) --no-cache env lean -o "$@" "ContextWireCheck.lean"

$(PROOF_CHECK_DIR)/support $(PROOF_CHECK_DIR)/support/Suite $(PROOF_CHECK_DIR)/stamps $(PROOF_CHECK_DIR)/logs:
	@mkdir -p "$@"

$(PROOF_CHECK_DIR)/stamps/%.done: $(PROOF_DIR)/%.lean $(PROOF_SUPPORT_OLEANS) $(PROOF_GENERATED) $(PROOF_CHECK_DEPS) | $(PROOF_CHECK_DIR)/stamps $(PROOF_CHECK_DIR)/logs proof.build
	@set -euo pipefail; \
	log="$(PROOF_CHECK_DIR)/logs/$*.out"; \
	time_log="$(PROOF_CHECK_DIR)/logs/$*.time"; \
	cd "$(PROOF_DIR)" && LEAN_PATH="$(PROOF_CHECK_DIR)/support:$${LEAN_PATH:-}" \
		$(LEAN) --no-cache env /usr/bin/time -l lean -s 262144 "$*.lean" >"$$log" 2>"$$time_log"; \
	printf 'check %s passed (%s bytes output)\n' "$*" "$$(wc -c < "$$log" | tr -d ' ')"; \
	touch "$@"

.PHONY: proof.checks reduce proof.reduce
proof.checks: $(PROOF_CHECK_STAMPS) ## Run closed whole-result kernel-reduction checks.
reduce: proof.checks
proof.reduce: proof.checks

.PHONY: proof.clean proof.mostlyclean proof.distclean
proof.mostlyclean: ## Remove proof build outputs but retain Lake packages.
	@rm -rf "$(PROOF_LAKE_DIR)/checks" "$(PROOF_LAKE_DIR)/build"

proof.clean: proof.mostlyclean ## Remove generated translation and proof outputs.
	@rm -rf "$(PROOF_TRANSLATION)" "$(PROOF_LAKE_DIR)"/translation.tmp.*

proof.distclean: proof.clean ## Remove all Lake state, including downloaded packages.
	@rm -rf "$(PROOF_LAKE_DIR)"
