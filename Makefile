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
# configuration lives in project.mk.
# ---

ifneq ($(filter 3.%,$(MAKE_VERSION)),)
$(error GNU Make version 4.x or higher is required. You are using version $(MAKE_VERSION). Please install GNU Make, e.g. gmake from Homebrew on macOS.)
endif

.DEFAULT_GOAL := check
ROOT_MAKEFILE := $(abspath $(lastword $(MAKEFILE_LIST)))
PROJECT_ROOT := $(patsubst %/,%,$(dir $(ROOT_MAKEFILE)))
SHELL := /bin/bash

GO_TARGET_PREFIX := go.
RUST_TARGET_PREFIX :=
MAKEFILE_TARGET_PREFIXES := RUST_TARGET_PREFIX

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
include $(PROJECT_ROOT)/make/fuzz.mk

##@ Project Targets

.PHONY: all check release adopter fmt lint clean mostlyclean distclean
all: go.all proto-lint spec-check ## Build, lint and test Rust and Go plus schema/AIP and spec checks.
check: all proof ## Complete uninstalled verification, including the Lake proof build.
release: check toolchain.test proof.checks fuzz.limits fuzz.check ## Run all checks plus backend tests, closed kernel-reduction checks and the comparison with the compiled translation.
adopter: bin-run.tests.adopter ## Build and run the outside adopter example.
fmt: go.fmt buf.format ## Format Go tooling and protobuf schemas (Rust fmt is included).
lint: go.lint proto-lint ## Run Go and Rust lint checks plus Buf/api-linter (Rust clippy is included).
clean: go.clean proof.clean spec.clean fixtures.clean fuzz.clean ## Remove build outputs while retaining package caches.
mostlyclean: go.mostlyclean proof.mostlyclean spec.clean fuzz.mostlyclean ## Remove local reports and temporary proof/check outputs.
distclean: go.distclean proof.distclean spec.distclean fixtures.clean fuzz.distclean ## Remove all generated state and downloaded dependencies.
