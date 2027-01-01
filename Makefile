# Usage
# ---
# GNU Make is the authoritative build, verification and release interface.
# Run `gmake help` for the complete target catalog. A bare `gmake` runs
# `check`: the Rust build/lint/tests, protobuf and AIP checks, Playwright spec
# checks and the Lean proof build. Run `gmake proof.checks` for direct kernel
# reductions, `gmake fuzz.check` to run the crate against its compiled
# translation and the other implementations, `gmake release` for all of it and
# `gmake extract` for a fresh translation.
#
# Adopters need only Rust; the Makefile keeps the proof toolchain separate.
# Machine-local overrides belong in config.mk (gitignored); durable project
# configuration lives in this Makefile.
# ---

ifneq ($(filter 3.%,$(MAKE_VERSION)),)
$(error GNU Make version 4.x or higher is required. You are using version $(MAKE_VERSION). Please install GNU Make, e.g. gmake from Homebrew on macOS.)
endif

.DEFAULT_GOAL := check
ROOT_MAKEFILE := $(abspath $(lastword $(MAKEFILE_LIST)))
PROJECT_ROOT := $(patsubst %/,%,$(dir $(ROOT_MAKEFILE)))
SHELL := /bin/bash

GO_TARGET_PREFIX := go.
RUST_TARGET_PREFIX := rust.
MAKEFILE_TARGET_PREFIXES := RUST_TARGET_PREFIX

PROJECT_NAME ?= authz

# ------------------------------------------------------------------- Rust
RUST_LOCKED ?= true
RUST_OFFLINE ?= true
RUST_BUILD_TARGETS_FLAGS ?= --all-targets
RUST_DENY_WARNINGS ?= true
RUST_CLIPPY_FLAGS ?= --all-targets
RUST_TEST_RUNNER ?= cargo
RUST_WORKSPACE_ROOTS ?= .
RUST_EXTRA_CRATE_PATHS ?= $(patsubst $(PROJECT_ROOT)/%/Cargo.toml,./%,$(wildcard $(addprefix $(PROJECT_ROOT)/,$(addsuffix /Cargo.toml,tests/adopter fuzz buf-plugin-authz examples/rust-tonic examples/rust-server))))
# What make/examples.mk makes for the crates there. The tests of the library use
# the API of the program.
RUST_PRE_BUILD_DEPS.examples.rust-server ?= $(PROJECT_ROOT)/examples/rust-server/api.pb
RUST_PRE_BUILD_DEPS.examples.rust-tonic ?= $(PROJECT_ROOT)/examples/rust-server/api.pb
RUST_CRATE_PATHS_EXCLUDE_PATTERNS ?= $(RUST_CRATE_PATHS_EXCLUDE_PATTERNS_DEFAULT)
RUST_TARGET_DIR ?= $(RUST_OUT_DIR)/target
RUST_FERRITIN_VERSION ?= 0.17.0
RUST_PUBLIC_API_VERSION ?= 0.53.0
RUST_EXAMPLE ?=

# --------------------------------------------------------------------- Go
# hack/google-api-linter pins the api-linter tool; it deliberately has no
# packages. The root has no Go module to pin the other tools, so they are here.
GO_MODULE_SLUGS_NO_PACKAGES ?= hack.google-api-linter
GO_MODULE_SLUGS_NO_UPDATE ?= hack.google-api-linter
# Libraries, which have nothing to put there.
GO_MODULE_SLUGS_NO_MAIN ?= examples.go-authz
# Programs go with the other build products instead of next to their sources.
GO_BUILD ?= $(GO) -C $(call go_module_slug_to_path,$1) build $(GO_FLAGS) \
	$(if $(filter $1,$(GO_MODULE_SLUGS_NO_PACKAGES) $(GO_MODULE_SLUGS_NO_MAIN)),,-o "$(PROJECT_ROOT)/.rust-out/go/")
STATICCHECK ?= $(GO) run honnef.co/go/tools/cmd/staticcheck@v0.8.2
BETTERALIGN ?= $(GO) run github.com/dkorunic/betteralign/cmd/betteralign@v0.16.3
GO_MODULE_PATHS_EXCLUDE_PATTERNS ?= %/.build %/target %/toolchain %/.rust-out %/.lake
SUBDIR_MAKEFILE_PATHS_EXCLUDE_PATTERNS ?= $(GO_MODULE_PATHS_EXCLUDE_PATTERNS)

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
# The stored traces need 11.2 MB, or 0.8 MB compressed, to show every transition
# of every world and each of FUZZ_FAULTS, and to reach what the kept inputs reach.
# Each trace of a server states its whole manifest.
FUZZ_TRACES_BYTES ?= 12000000

# ----------------------------------------------------------- Spec checks
INDEX_HTML ?= $(PROJECT_ROOT)/index.html
SPEC_JS_SCRIPT ?= $(PROJECT_ROOT)/tests/spec/index.mjs

-include $(PROJECT_ROOT)/config.mk

include $(PROJECT_ROOT)/make/go.mk
include $(PROJECT_ROOT)/make/rust.mk
include $(PROJECT_ROOT)/make/buf.mk
include $(PROJECT_ROOT)/make/aip.mk
include $(PROJECT_ROOT)/make/fixtures.mk
include $(PROJECT_ROOT)/make/toolchain.mk
include $(PROJECT_ROOT)/make/kernel.mk
include $(PROJECT_ROOT)/make/proof.mk
include $(PROJECT_ROOT)/make/spec.mk
include $(PROJECT_ROOT)/make/ts.mk
include $(PROJECT_ROOT)/make/examples.mk
include $(PROJECT_ROOT)/make/fuzz.mk

# The library is the default crate. The others are not part of it, so rust.mk
# leaves them out of rust.all and its relatives. Its clean targets include them.
_extra_crates := $(foreach p,$(RUST_EXTRA_CRATE_PATHS),$(call rust_crate_path_to_slug,$p))
_every_crate = $(RUST_TARGET_PREFIX)$1 $(addprefix $(RUST_TARGET_PREFIX)$1.,$(_extra_crates))

##@ Project Targets

.PHONY: all check release adopter fmt lint clean mostlyclean distclean
all: $(call _every_crate,all) go.all ts.all proto-lint buf.plugin-check spec-check ## Build, lint and test Rust, Go and TypeScript plus schema/AIP and spec checks.
check: all proof ## Complete uninstalled verification, including the Lake proof build.
release: check toolchain.test proof.checks fuzz.limits fuzz.check fuzz.behavior ## Run all checks plus backend tests, closed kernel-reduction checks and the comparisons with the compiled translation and the other implementations.
adopter: rust.bin-run.tests.adopter ## Build and run the outside adopter example.
fmt: $(call _every_crate,fmt) go.fmt buf.format ## Format Rust, Go and protobuf sources.
lint: $(call _every_crate,lint) go.lint ts.check proto-lint ## Run Rust, Go and TypeScript lint checks plus Buf/api-linter.
clean: rust.clean go.clean proof.clean spec.clean fixtures.clean fuzz.clean examples.clean ## Remove build outputs while retaining package caches.
mostlyclean: rust.mostlyclean go.clean proof.mostlyclean spec.clean fuzz.mostlyclean ## Remove local reports and temporary proof/check outputs.
distclean: rust.distclean go.clean proof.distclean spec.distclean fixtures.clean fuzz.distclean ts.distclean examples.clean ## Remove all generated state and downloaded dependencies.
