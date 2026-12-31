# make/toolchain.mk: the pinned Charon and Aeneas translators, built from the
# toolchain/ submodules. Each carries local commits over an upstream base; the
# same commits are recorded in order under toolchain/patches. After committing
# in a submodule and staging its gitlink, append the patch name to its list and
# run `gmake toolchain.patches toolchain.build toolchain.check`.

TOOLCHAIN_AENEAS_DIR ?= $(PROJECT_ROOT)/toolchain/aeneas
TOOLCHAIN_CHARON_DIR ?= $(PROJECT_ROOT)/toolchain/charon
AENEAS ?= $(TOOLCHAIN_AENEAS_DIR)/bin/aeneas
CHARON ?= $(TOOLCHAIN_CHARON_DIR)/bin/charon
CHARON_DRIVER ?= $(TOOLCHAIN_CHARON_DIR)/bin/charon-driver
CHARON_VERSION ?= 0.1.343

# ------------------------------------------------------------------ Rust
PROOF_RUST_TOOLCHAIN ?= nightly-2026-11-25
PROOF_RUSTC_HASH ?= 739adecd444342128b4ef32cbbd8352856cb1651
PROOF_TARGET ?= aarch64-apple-darwin
PROOF_RUST_COMPONENTS ?= rustc-dev,llvm-tools,rust-src,miri,rustfmt,clippy

# ----------------------------------------------------------------- OCaml
OPAM ?= opam
OPAM_SWITCH ?= authz
OPAM_EXPORT ?= $(PROJECT_ROOT)/proof/ocaml.export
OPAM_REPOSITORY_NAME ?= authz-pinned
OPAM_REPOSITORY_URL ?= git+https://github.com/ocaml/opam-repository.git\#75ac149cb6ddb07d8995da720498435a3ec008f9

# --------------------------------------------------------------- Patches
PATCHES_DIR ?= $(PROJECT_ROOT)/toolchain/patches
AENEAS_PATCH_BASE ?= ab0f2177190919e93e9ad19ede397c239ab229eb
AENEAS_PATCHES ?= aeneas-a0bd042e-lean-bounded aeneas-reduction-scale \
	aeneas-stack-reduction aeneas-bounded-collections aeneas-skew-push \
	aeneas-slice-index aeneas-slice-index-tests aeneas-slice-layout \
	aeneas-bitwise-scalars aeneas-integer-instances
CHARON_PATCH_BASE ?= a6031c2cc17e5e9612bcaa7257c715e2d3d49a61
CHARON_PATCHES ?= charon-e9543fedb-borrowed-arrays
TOOLCHAIN_PATCH_FILES := $(patsubst %,$(PATCHES_DIR)/%.patch,$(CHARON_PATCHES) $(AENEAS_PATCHES))

# --------------------------------------------------------- Backend tests
TOOLCHAIN_LAKE ?= CI=1 MATHLIB_NO_CACHE_ON_UPDATE=1 lake --no-cache
AENEAS_BACKEND_TARGETS ?= $(addprefix Aeneas.Bounded.,Simulation SkewLaws StringLaws ScalarLaws Membership Reduction)
AENEAS_TEST_TARGETS ?= Bounded BoundedSlices BoundedStrings LoopPrefix LoopExits BorrowedArrays

# $(call toolchain_series,<repository>,<base>,<tip>,<patch names>) defines two
# shell functions over a commit range: series_count checks its length, and
# series_each runs a command with each commit and its patch file.
define toolchain_series
series_count() { \
	test "$$(git -C "$(1)" rev-list --count "$(2)..$(3)")" = "$(words $(4))" || { \
		printf 'Expected %s commits over %s in %s\n' "$(words $(4))" "$(2)" "$(1)" >&2; return 1; }; \
}; \
series_each() { \
	local commits commit name; \
	commits="$$(git -C "$(1)" rev-list --reverse "$(2)..$(3)")"; \
	set -- "$$1" $(4); \
	for commit in $$commits; do \
		name="$$2"; "$$1" "$(1)" "$$commit" "$(PATCHES_DIR)/$$name.patch" || return 1; \
		set -- "$$1" "$${@:3}"; \
	done; \
}
endef

# The trailing signature is the version of the local Git, not part of a patch.
toolchain_format_patch = git -C "$$1" format-patch -1 --stdout --full-index --no-renames --no-signature "$$2"

##@ Toolchain Targets

.PHONY: toolchain toolchain.build toolchain.charon toolchain.aeneas
toolchain: toolchain.build toolchain.check ## Build both pinned translators and verify them.
toolchain.build: toolchain.charon toolchain.aeneas ## Rebuild both pinned translators.

toolchain.charon: toolchain.rust ## Rebuild pinned Charon from source.
	cd "$(TOOLCHAIN_CHARON_DIR)/charon" && \
		env -u CARGO_TARGET_DIR -u IN_CI -u CHARON_GIT_COMMIT -u CHARON_TOOLCHAIN_IS_IN_PATH \
		RUSTUP_TOOLCHAIN="$(PROOF_RUST_TOOLCHAIN)" cargo build --locked --release --bin charon --bin charon-driver
	@mkdir -p "$(TOOLCHAIN_CHARON_DIR)/bin"
	cp "$(TOOLCHAIN_CHARON_DIR)/charon/target/release/charon" \
		"$(TOOLCHAIN_CHARON_DIR)/charon/target/release/charon-driver" "$(TOOLCHAIN_CHARON_DIR)/bin/"

toolchain.aeneas: toolchain.ocaml toolchain.links ## Rebuild pinned Aeneas from source with the pinned OCaml switch.
	env -u IN_CI -u AENEAS_VERSION RUSTUP_TOOLCHAIN="$(PROOF_RUST_TOOLCHAIN)" \
		$(OPAM) exec --switch="$(OPAM_SWITCH)" -- $(MAKE) -C "$(TOOLCHAIN_AENEAS_DIR)" build

.PHONY: toolchain.submodules toolchain.links toolchain.rust toolchain.ocaml
toolchain.submodules: ## Check out the translators at their pinned gitlinks.
	git -C "$(PROJECT_ROOT)" submodule update --init --recursive -- "$(TOOLCHAIN_AENEAS_DIR)" "$(TOOLCHAIN_CHARON_DIR)"

toolchain.links: ## Point Aeneas at the pinned Charon checkout.
	@test -e "$(TOOLCHAIN_AENEAS_DIR)/charon" || ln -s ../charon "$(TOOLCHAIN_AENEAS_DIR)/charon"

toolchain.rust: ## Install the pinned Rust nightly and its components.
	@rustup run "$(PROOF_RUST_TOOLCHAIN)" rustc -V >/dev/null 2>&1 || \
		rustup toolchain install "$(PROOF_RUST_TOOLCHAIN)" --profile minimal --component "$(PROOF_RUST_COMPONENTS)"

# Import does not restore the compiler field, which only marks base packages.
toolchain.ocaml: ## Create the pinned OCaml switch in the standard opam root.
	@set -euo pipefail; \
	$(OPAM) var root --global >/dev/null 2>&1 || $(OPAM) init --bare --no-setup --no-opamrc --yes; \
	if ! $(OPAM) switch list --short | grep -qxF "$(OPAM_SWITCH)"; then \
		$(OPAM) repository add "$(OPAM_REPOSITORY_NAME)" "$(OPAM_REPOSITORY_URL)" --dont-select --yes; \
		$(OPAM) switch import "$(OPAM_EXPORT)" --switch="$(OPAM_SWITCH)" \
			--repositories="$(OPAM_REPOSITORY_NAME)" --no-switch --yes; \
	fi; \
	tmp="$$(mktemp -d)"; \
	trap 'rm -rf "$$tmp"' EXIT; \
	$(OPAM) switch export "$$tmp/ocaml.export" --switch="$(OPAM_SWITCH)"; \
	packages() { awk '/^compiler: \[/ {skip=1} !skip; /^\]/ {skip=0}' "$$1"; }; \
	cmp <(packages "$$tmp/ocaml.export") <(packages "$(OPAM_EXPORT)") || { \
		printf 'Switch %s differs from %s; run opam switch remove %s and retry\n' \
			"$(OPAM_SWITCH)" "$(OPAM_EXPORT)" "$(OPAM_SWITCH)" >&2; exit 1; }

.PHONY: toolchain.patches
toolchain.patches: ## Record the local translator commits under toolchain/patches.
	@set -euo pipefail; \
	record() { $(toolchain_format_patch) > "$$3" && printf 'recorded %s\n' "$$3"; }; \
	$(call toolchain_series,$(TOOLCHAIN_AENEAS_DIR),$(AENEAS_PATCH_BASE),HEAD,$(AENEAS_PATCHES)); \
	series_count; series_each record; \
	pin="$$(tail -n 1 "$(TOOLCHAIN_AENEAS_DIR)/charon-pin")"; \
	$(call toolchain_series,$(TOOLCHAIN_CHARON_DIR),$(CHARON_PATCH_BASE),$$pin,$(CHARON_PATCHES)); \
	series_count; series_each record

.PHONY: toolchain.check
toolchain.check: ## Verify pinned translator gitlinks, patches and built binaries.
	@set -euo pipefail; \
	aeneas="$(TOOLCHAIN_AENEAS_DIR)"; charon="$(TOOLCHAIN_CHARON_DIR)"; \
	for name in aeneas charon; do \
		repo="$(PROJECT_ROOT)/toolchain/$$name"; \
		test -f "$$repo/.git"; \
		test "$$(git -C "$$repo" rev-parse HEAD)" = "$$(git -C "$(PROJECT_ROOT)" rev-parse ":toolchain/$$name")" || { \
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
	same() { $(toolchain_format_patch) | cmp - "$$3" || { \
		printf '%s differs from %s; run gmake toolchain.patches and review it\n' "$$2" "$$3" >&2; return 1; }; }; \
	$(call toolchain_series,$(TOOLCHAIN_CHARON_DIR),$(CHARON_PATCH_BASE),$$pin,$(CHARON_PATCHES)); \
	series_count; series_each same; \
	$(call toolchain_series,$(TOOLCHAIN_AENEAS_DIR),$(AENEAS_PATCH_BASE),HEAD,$(AENEAS_PATCHES)); \
	series_count; series_each same; \
	test "$$aeneas/src/charon" -ef "$$charon" || { \
		printf 'Link toolchain/aeneas/charon to ../charon\n' >&2; exit 1; }; \
	cmp "$(CHARON)" "$$charon/charon/target/release/charon"; \
	cmp "$(CHARON_DRIVER)" "$$charon/charon/target/release/charon-driver"; \
	cmp "$(AENEAS)" "$$aeneas/src/_build/default/main.exe"; \
	test "$$("$(CHARON)" version)" = "$(CHARON_VERSION) ($$charon_head)" || { \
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

.PHONY: toolchain.test
toolchain.test: ## Build the bounded backend's laws, kernel regressions and upstream tests.
	cd "$(TOOLCHAIN_AENEAS_DIR)/backends/lean" && $(TOOLCHAIN_LAKE) --wfail build $(AENEAS_BACKEND_TARGETS)
	cd "$(TOOLCHAIN_AENEAS_DIR)/tests/lean" && $(TOOLCHAIN_LAKE) build $(AENEAS_TEST_TARGETS)
