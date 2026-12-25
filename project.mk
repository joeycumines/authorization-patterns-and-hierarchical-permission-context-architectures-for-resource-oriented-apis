# Durable project configuration and hooks. Included by the modular makefiles.
# Machine-specific overrides belong in gitignored config.mk.
ifndef PROJECT_MK_INCLUDED
PROJECT_MK_INCLUDED := 1

PROJECT_NAME ?= authz

# ------------------------------------------------------------------- Rust
RUST_LOCKED ?= true
RUST_OFFLINE ?= true
RUST_BUILD_TARGETS_FLAGS ?= --all-targets
RUST_DENY_WARNINGS ?= true
RUST_CLIPPY_FLAGS ?= --all-targets
RUST_TEST_RUNNER ?= cargo
RUST_WORKSPACE_ROOTS ?= .
RUST_EXTRA_CRATE_PATHS ?= $(patsubst $(PROJECT_ROOT)/%/Cargo.toml,./%,$(wildcard $(PROJECT_ROOT)/tests/adopter/Cargo.toml $(PROJECT_ROOT)/fuzz/Cargo.toml))
RUST_CRATE_PATHS_EXCLUDE_PATTERNS ?= $(RUST_CRATE_PATHS_EXCLUDE_PATTERNS_DEFAULT)
RUST_OUT_DIR ?= $(PROJECT_ROOT)/.rust-out
RUST_TARGET_DIR ?= $(RUST_OUT_DIR)/target
RUST_EXAMPLE ?=

# --------------------------------------------------------------------- Go
# hack/google-api-linter pins the api-linter tool; it deliberately has no
# packages. The root has no Go module to pin the other tools, so they are here.
GO_MODULE_SLUGS_NO_PACKAGES ?= hack.google-api-linter
GO_MODULE_SLUGS_NO_UPDATE ?= hack.google-api-linter
# Programs go with the other build products instead of next to their sources.
GO_BUILD ?= $(GO) -C $(call go_module_slug_to_path,$1) build $(GO_FLAGS) \
	$(if $(filter $1,$(GO_MODULE_SLUGS_NO_PACKAGES)),,-o "$(PROJECT_ROOT)/.rust-out/go/")
STATICCHECK ?= $(GO) run honnef.co/go/tools/cmd/staticcheck@v0.8.2
BETTERALIGN ?= $(GO) run github.com/dkorunic/betteralign/cmd/betteralign@v0.16.3
GO_MODULE_PATHS_EXCLUDE_PATTERNS ?= %/.build %/target %/toolchain %/.rust-out %/.lake

# ------------------------------------------------------------------- Buf
BUF_INPUT ?= .
BUF_GENERATE_FLAGS ?= --template $(PROJECT_ROOT)/buf.gen.yaml
BUF_EXPORT_OUTPUT ?= $(RUST_OUT_DIR)/proto/export
BUF_DESCRIPTOR_SET ?= $(RUST_OUT_DIR)/proto/authz_descriptors.pb

# ------------------------------------------------------------------- AIP
AIP_DIR ?= $(HOME)/dev/google.aip.dev
API_LINTER_GO_DIR ?= $(PROJECT_ROOT)/hack/google-api-linter
API_LINTER_CONFIG ?= $(PROJECT_ROOT)/google-api-linter.yaml
API_LINTER_TOOL ?= github.com/googleapis/api-linter/cmd/api-linter

# ----------------------------------------------------------------- Proof
PROOF_DIR ?= $(PROJECT_ROOT)/proof
PROOF_LAKE_DIR ?= $(PROOF_DIR)/.lake
PROOF_TRANSLATION ?= $(PROOF_LAKE_DIR)/translation
LEAN ?= lake
LEAN_TOOLCHAIN ?= leanprover/lean4:v4.36.0

# ------------------------------------------------------------- Fixtures
FIXTURES_DIR ?= $(PROJECT_ROOT)/tests/fixtures

# ----------------------------------------------------------------- Fuzz
# The stored traces need 8.8 MB, or 0.9 MB compressed, to show every transition
# of every world and each of FUZZ_FAULTS, and to reach what the kept inputs reach.
FUZZ_TRACES_BYTES ?= 9500000

# ----------------------------------------------------------- Spec checks
INDEX_HTML ?= $(PROJECT_ROOT)/index.html
SPEC_JS_SCRIPT ?= $(PROJECT_ROOT)/tests/spec/index.mjs

endif
