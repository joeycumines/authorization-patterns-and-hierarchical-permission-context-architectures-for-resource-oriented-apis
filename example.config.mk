# Copy to config.mk and adapt. config.mk is gitignored and may be deleted
# at any time. Keep durable build rules in the Makefile and reusable host
# settings or launcher targets here in example.config.mk.
#
# Set RUST_OUT_DIR before the Makefile includes modules that declare file targets.

RUST_LOCAL_CACHE ?= $(HOME)/.cache/$(notdir $(PROJECT_ROOT))/rust
RUST_OUT_DIR ?= $(RUST_LOCAL_CACHE)/out
RUST_TARGET_DIR ?= $(RUST_LOCAL_CACHE)/target
GIT_BASH ?= C:/Program Files/Git/bin/bash.exe

ifeq ($(.DEFAULT_GOAL),)
.DEFAULT_GOAL := $(RUST_TARGET_PREFIX)all
endif

ifndef CUSTOM_TARGETS_DEFINED
CUSTOM_TARGETS_DEFINED := 1

##@ Custom Targets

# Requires Docker, Bash and Python 3.11 or later on the host. On Windows
# set SHELL for this target to $(GIT_BASH) and adapt Docker mount paths.
# Use a project-specific Docker volume for each cache. The first run needs
# network access. The second run mounts the same caches with networking off.
RUST_CI_IMAGE ?= rust:bookworm
RUST_CI_VOLUME ?= $(notdir $(PROJECT_ROOT))-rust-ci

.PHONY: make-all-in-container
make-all-in-container: SHELL := /bin/bash
make-all-in-container: .SHELLFLAGS := -euo pipefail -c
make-all-in-container: ## Fetch pinned dependencies and run the complete suite offline.
	@set -euo pipefail; \
	channel="$$(python3 -c 'import sys,tomllib; print(tomllib.load(open(sys.argv[1],"rb"))["toolchain"]["channel"])' "$(PROJECT_ROOT)/rust-toolchain.toml")"; \
	test -n "$$channel"; \
	opts=(--rm -v "$(PROJECT_ROOT):/src:ro" -w /src \
		-v "$(RUST_CI_VOLUME)-toolchains:/usr/local/rustup" \
		-v "$(RUST_CI_VOLUME)-cache:/cache" \
		-e CARGO_HOME=/cache/cargo -e RUSTUP_TOOLCHAIN="$$channel"); \
	flags=(RUST_OUT_DIR=/cache/out RUST_TARGET_DIR=/cache/target RUST_LOCKED=true); \
	docker run "$${opts[@]}" "$(RUST_CI_IMAGE)" sh -ec \
		'rustup toolchain install "$$RUSTUP_TOOLCHAIN" --profile minimal -c rustfmt -c clippy && make $(RUST_TARGET_PREFIX)fetch RUST_OFFLINE=false "$$@"' sh "$${flags[@]}"; \
	docker run "$${opts[@]}" --network=none "$(RUST_CI_IMAGE)" make $(RUST_TARGET_PREFIX)all RUST_OFFLINE=true "$${flags[@]}"
endif
