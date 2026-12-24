# make/kernel.mk: the Lean kernels that run the closed checks.
#
# `standard` is the release named in proof/lean-toolchain. It builds the
# proofs, and nothing another kernel accepts is ever an input to it. Every
# other kernel is an additional checker, built from a pinned Lean checkout. It
# reads what the standard kernel built and writes only below
# proof/.lake/checks/<kernel>. Select one for a run with KERNEL:
#
#   gmake kernel.build.evaluator
#   gmake proof.checks KERNEL=evaluator
#
# To add a kernel, add its source as a submodule at the Lean version of
# proof/lean-toolchain, its name to KERNELS, and here or in project.mk:
#
#   KERNEL_DIR.<name>      the checkout
#   KERNEL_BASE.<name>     the upstream commit its changes start from
#   KERNEL_PATCHES.<name>  one name per commit, recorded in toolchain/patches
#
# Building Lean needs CMake, GMP, libuv and pkg-config. Its first build also
# fetches the sources of CaDiCaL and mimalloc that Lean pins.

KERNEL ?= standard
KERNELS ?= standard evaluator

# Evaluates closed terms in a call-by-need machine instead of substituting.
KERNEL_DIR.evaluator ?= $(PROJECT_ROOT)/toolchain/lean4
KERNEL_BASE.evaluator ?= 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
KERNEL_PATCHES.evaluator ?= lean4-closed-evaluator lean4-closed-evaluator-sharing

KERNEL_CMAKE ?= cmake
KERNEL_CMAKE_FLAGS ?=
KERNEL_BUILD_JOBS ?= $(shell getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)

ifeq ($(filter $(KERNEL),$(KERNELS)),)
$(error Unknown kernel '$(KERNEL)'. Set KERNEL to one of: $(KERNELS))
endif

_kernel_built := $(filter-out standard,$(KERNELS))
_kernel_release = $(1)/build/release
_kernel_program = $(call _kernel_release,$(KERNEL_DIR.$(1)))/stage1/bin/lean
_kernel_commit = $(call _kernel_release,$(KERNEL_DIR.$(1)))/kernel.commit

# The program that runs a check, and the kernel check it needs first.
KERNEL_LEAN := $(if $(filter standard,$(KERNEL)),lean,$(call _kernel_program,$(KERNEL)))
KERNEL_READY := $(if $(filter standard,$(KERNEL)),,kernel.check.$(KERNEL))

##@ Kernel Targets

.PHONY: kernels
kernels: ## List the kernels the closed checks can run on. KERNEL selects one.
	@$(foreach k,$(KERNELS),printf '%s%-12s %s\n' "$(if $(filter $(k),$(KERNEL)),* ,  )" "$(k)" \
		"$(if $(filter standard,$(k)),$(LEAN_TOOLCHAIN),$(KERNEL_DIR.$(k):$(PROJECT_ROOT)/%=%))";)

.PHONY: kernel.sources kernel.build kernel.check kernel.patches kernel.test kernel.clean
kernel.sources: $(addprefix kernel.sources.,$(_kernel_built)) ## Check out the sources of every additional kernel.
kernel.build: $(addprefix kernel.build.,$(_kernel_built)) ## Build every additional kernel.
kernel.check: $(addprefix kernel.check.,$(_kernel_built)) ## Verify every additional kernel against its pin.
kernel.patches: $(addprefix kernel.patches.,$(_kernel_built)) ## Record the local commits of every additional kernel.
kernel.test: $(addprefix kernel.test.,$(_kernel_built)) ## Run Lean's own test suite on every additional kernel.
kernel.clean: $(addprefix kernel.clean.,$(_kernel_built)) ## Remove the builds of every additional kernel.

_kernel_targets := sources build check patches test clean
.PHONY: $(foreach t,$(_kernel_targets),$(addprefix kernel.$(t).,$(KERNELS)))
$(foreach t,$(_kernel_targets),$(eval kernel.$(t).standard: ;@:))

$(addprefix kernel.sources.,$(_kernel_built)): kernel.sources.%:
	@test -e "$(KERNEL_DIR.$*)/.git" || \
		git -C "$(PROJECT_ROOT)" submodule update --init --depth 1 -- "$(KERNEL_DIR.$*)"

# Lean's own build finds what is stale. Only a build of committed sources
# records its commit, and kernel.check accepts no other.
$(addprefix kernel.build.,$(_kernel_built)): kernel.build.%: kernel.sources.%
	@rm -f "$(call _kernel_commit,$*)"
	cd "$(KERNEL_DIR.$*)" && $(KERNEL_CMAKE) --preset release $(KERNEL_CMAKE_FLAGS)
	+$(MAKE) -C "$(call _kernel_release,$(KERNEL_DIR.$*))" -j "$(KERNEL_BUILD_JOBS)" stage1
	@if test -z "$$(git -C "$(KERNEL_DIR.$*)" status --porcelain)"; then \
		git -C "$(KERNEL_DIR.$*)" rev-parse HEAD > "$(call _kernel_commit,$*)"; fi

$(addprefix kernel.check.,$(_kernel_built)): kernel.check.%:
	@set -euo pipefail; \
	repo="$(KERNEL_DIR.$*)"; lean="$(call _kernel_program,$*)"; \
	test -e "$$repo/.git" || { printf 'Run gmake kernel.build.%s\n' "$*" >&2; exit 1; }; \
	head="$$(git -C "$$repo" rev-parse HEAD)"; \
	test "$$head" = "$$(git -C "$(PROJECT_ROOT)" rev-parse ":$${repo#$(PROJECT_ROOT)/}")" || { \
		printf 'Check out %s at its pinned gitlink\n' "$$repo" >&2; exit 1; }; \
	test -z "$$(git -C "$$repo" status --porcelain)" || { \
		printf 'Unexpected local changes in %s\n' "$$repo" >&2; exit 1; }; \
	same() { $(toolchain_format_patch) | cmp - "$$3" || { \
		printf '%s differs from %s; run gmake kernel.patches.%s and review it\n' "$$2" "$$3" "$*" >&2; return 1; }; }; \
	$(call toolchain_series,$(KERNEL_DIR.$*),$(KERNEL_BASE.$*),HEAD,$(KERNEL_PATCHES.$*)); \
	series_count; series_each same; \
	test -x "$$lean" && test "$$(cat "$(call _kernel_commit,$*)" 2>/dev/null)" = "$$head" || { \
		printf 'Rebuild the %s kernel from this checkout: gmake kernel.build.%s\n' "$*" "$*" >&2; exit 1; }; \
	test "leanprover/lean4:v$$("$$lean" --short-version)" = "$$(cat "$(PROOF_DIR)/lean-toolchain")" || { \
		printf 'The %s kernel is not the Lean version of %s\n' "$*" "$(PROOF_DIR)/lean-toolchain" >&2; exit 1; }; \
	printf 'kernel verified: %s %s\n' "$*" "$$head"

$(addprefix kernel.patches.,$(_kernel_built)): kernel.patches.%:
	@set -euo pipefail; \
	record() { $(toolchain_format_patch) > "$$3" && printf 'recorded %s\n' "$$3"; }; \
	$(call toolchain_series,$(KERNEL_DIR.$*),$(KERNEL_BASE.$*),HEAD,$(KERNEL_PATCHES.$*)); \
	series_count; series_each record

$(addprefix kernel.test.,$(_kernel_built)): kernel.test.%: kernel.build.%
	CTEST_PARALLEL_LEVEL="$(KERNEL_BUILD_JOBS)" CTEST_OUTPUT_ON_FAILURE=1 \
		$(MAKE) -C "$(call _kernel_release,$(KERNEL_DIR.$*))" test

$(addprefix kernel.clean.,$(_kernel_built)): kernel.clean.%:
	@rm -rf "$(KERNEL_DIR.$*)/build"
