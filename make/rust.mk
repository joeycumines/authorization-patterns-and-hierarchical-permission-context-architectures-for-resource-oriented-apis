# MIT License
#
# Copyright (c) 2026 Joseph Cumines
#
# Permission is hereby granted, free of charge, to any person obtaining a copy
# of this software and associated documentation files (the "Software"), to deal
# in the Software without restriction, including without limitation the rights
# to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
# copies of the Software, and to permit persons to whom the Software is
# furnished to do so, subject to the following conditions:
#
# The above copyright notice and this permission notice shall be included in all
# copies or substantial portions of the Software.
#
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
# IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
# FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
# AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
# LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
# OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
# SOFTWARE.


# Usage
# ---
# GNU Make 3.81 or newer. Copy this file to Makefile and run make help.
# A plain make builds, checks formatting, runs Clippy and tests. Use
# make $(RUST_TARGET_PREFIX)build for compilation alone. Cargo owns its cache.
#
# To combine languages, put these lines in the root Makefile before includes.
#   ROOT_MAKEFILE := $(abspath $(lastword $(MAKEFILE_LIST)))
#   PROJECT_ROOT := $(patsubst %/,%,$(dir $(ROOT_MAKEFILE)))
#   GO_TARGET_PREFIX := go.
#   SWIFT_TARGET_PREFIX := swift.
#   RUST_TARGET_PREFIX := rust.
#   MAKEFILE_TARGET_PREFIXES += SWIFT_TARGET_PREFIX RUST_TARGET_PREFIX
#   include make/go.mk make/swift.mk make/rust.mk
# Register Rust before including go.mk first. Its help captures prefixes
# immediately. Rust's help reads them when invoked. Set .DEFAULT_GOAL in a
# mixed build. Guard project.mk and config.mk recipes against repeated includes.
# Go reserves run.<dir> even when prefixed. Rust uses bin-run.<crate> and
# leaves repository-wide subdirectory runners to the including Makefile.
#
# GNU target          Action
# all, check          Build, then lint and test uninstalled code
# check.<slug>        cargo check for one crate, cargo-check for all defaults
# install             Stage and install native outputs under DESTDIR + prefix
# install-strip       Strip installed programs and libraries only
# installdirs         Create installation directories
# uninstall           Remove the selected installed files
# installcheck        Check installed files and any configured smoke test
# mostlyclean         Remove local reports and temporary data
# clean               Also clean Cargo caches, staged files and bare outputs
# distclean           Also remove metadata, vendor output and configured files
# maintainer-clean    Also remove configured regenerable maintainer files
# html, doc           Build rustdoc HTML
# api, api-all        Documented public Rust outline for default or all libraries
#   make api.<slug> RUST_API_MODULE=module::submodule > api.txt
#   Keep the rust-api renderer directory alongside this file.
# doc-text, doc-all   Browse docs via ferritin
# doc-search          Search textual API docs via ferritin
# doc-json            Emit nightly rustdoc JSON under RUST_DOC_JSON_DIR
# public-api          Export public signatures with parameter names and all impls
#   make public-api.<slug> > api.txt
#   make doc-all.<slug> > docs.txt
#   Use RUST_PUBLIC_API_FLAGS=-sss for a compact signature list.
# toolchain-install-doc  Install nightly doc toolchain and rust-docs-json
# dist, package       Prepare publishable .crate archives
# Cargo has no corresponding info, dvi, pdf, ps, install-info, install-dvi,
# install-pdf, install-ps or TAGS output. These targets are omitted.
#
# Discovery stops at each outer Cargo.toml. Cargo supplies members, target
# names, publish settings and defaults. Set RUST_WORKSPACE_ROOTS to a list of
# directories to select independent roots, including a nested workspace.
# RUST_EXTRA_CRATE_PATHS adds individual packages, including ../siblings.
# Slugs are root, crates.core for ./crates/core, external.name for ../name.
# Use simple directory names without Make syntax, whitespace or ~ in lists.
# Run make from the project directory for roots containing spaces.
# No Cargo or JSON reader, or -n/-t/-q, means approximate manifest discovery.
# It cannot infer inheritance, excludes, features or all target names. Dry
# runs avoid executing Cargo, so inspect debug-vars for the actual selection.
#
# Try make -j4 $(RUST_TARGET_PREFIX)all, $(RUST_TARGET_PREFIX)test.crates.core
# RUST_TEST_BIN=api ARGS=--nocapture or $(RUST_TARGET_PREFIX)bin-run.root
# RUST_BIN=my-cli. ARGS and flag buckets are whitespace-separated argv words.
# Use RUST_TEST_FILTER for one string, or a callable command for complex argv.
# Nextest treats no tests as an error and omits doctests. Configure JUnit in
# the default profile with RUST_JUNIT_DIR. .config/nextest.toml takes precedence.
# Batching groups compatible default packages by workspace. Per-crate flags
# or RUST_DAG__crates__host = crates.guest select individual builds. Cargo
# serializes concurrent writers to the same target directory. Use separate
# directories across workspaces, or RUST_BATCH=false to run individual jobs.
#
# Set O=/writable/build or RUST_OUT_DIR to relocate outputs. Keep an up-to-date
# Cargo.lock and use RUST_LOCKED=true with read-only sources. Cargo build
# scripts and custom hooks must also keep generated files outside the source.
# RUST_TARGET_TRIPLE=host-tuple explicitly separates host and target flags.
# Use RUST_TARGET_JSON for a custom spec, and RUST_BUILD_STD=core,alloc
# with a nightly toolchain and rust-src when building a private sysroot.
# Run fetch then vendor and use the printed source config with RUST_CARGO_CONFIG.
# RUST_FROZEN=true requests locked, offline builds. Pass compiler, linker and
# runner settings through the environment or Cargo configuration.
#
# Consumer             Make interface
# C, Go, Swift         Depend on staged libraries, header and <slug>.ldflags
# Python, Node, WASM   Set RUST_CRATE_TYPE and RUST_STAGE_NAME for the ABI
# Mobile, firmware     Set RUST_TARGET_TRIPLES, bundle staged slices downstream
# Code generators      RUST_PRE_BUILD_DEPS and RUST_PRE_BUILD_CMD precede compilation
# Foreign drivers      Override RUST_BUILD.<slug> or use rust_cargo_flags
# Single Rust source   List RUST_RUSTC_UNITS, then run rustc or rustc-test
#
# Query with make -s --no-print-directory $(RUST_TARGET_PREFIX)print-artifact-path
# RUST_CRATE=root RUST_ARTIFACT_KIND=staticlib. Before staging this estimates
# Cargo's public path. Staging records the actual compiler artifact. A missing
# JSON reader requires the conventional layout. A renamed stage selects one
# output. Duplicate filenames use slug subdirectories in staging and installation.
# Use the same overrides on queries as on stage. Use separate output roots
# for concurrent incompatible configurations. Install one target at a time.
# For cargo-c list its final installed paths, without DESTDIR, in
# RUST_CINSTALL_FILES.<slug> for installcheck, install-strip and uninstall.
# POSIX staging uses cmp and cksum. Native cmd uses fc and copy. Run linker
# capture in a POSIX shell. On Windows give make
# forward-slash paths and keep shell metacharacters out of flag buckets.
# Set RUST_USE_DEP_INFO=true to supplement source prerequisites with .d files.
# Set RUST_EXTRA_DEPS.<slug> for external sources and generated inputs. Cargo's
# dep-info cannot describe every environmental change. Clean when changing
# untracked build inputs or external compiler options.
#
# Use one facade staticlib or separate cdylibs. Linking multiple Rust staticlibs
# can duplicate std, allocator and panic symbols. Keep native flags in order.
# On windows-gnu a libwindows.*.a import archive may exist only in the Cargo
# registry and be absent from system MinGW. Supply its search path explicitly.

# BSD make evaluates .error immediately. GNU Make sees a dot target with
# no prerequisites. Keep the GNU check separate for an empty MAKE_VERSION.
_r_colon := :
.error ${:UGNU Make required. Run gmake on macOS.}$(strip $(_r_colon))
ifeq ($(strip $(MAKE_VERSION)),)
$(error GNU Make is required. Run gmake on macOS)
endif


# simple variables that either represent invariants, or need to be interacted
# with in an imperative manner, e.g. "building" values across includes, without
# separating the output of each include into its own discrete variable

# windows gnu make seems to append includes to the end of MAKEFILE_LIST
# hence the simple variable assignment, prior to any includes
ifeq ($(ROOT_MAKEFILE),)
ROOT_MAKEFILE := $(abspath $(lastword $(MAKEFILE_LIST)))
endif

# A root in CURDIR may contain spaces. GNU Make's dir splits words.
ifeq ($(ROOT_MAKEFILE),$(CURDIR)/Makefile)
ifeq ($(PROJECT_ROOT),)
PROJECT_ROOT := $(CURDIR)
endif
endif

# used to support changing the working directory + resolve relative paths
ifeq ($(PROJECT_ROOT),)
PROJECT_ROOT := $(patsubst %/,%,$(dir $(ROOT_MAKEFILE)))
endif

# N.B. this is a multi-platform makefile
# so far only two switching cases have been required (Windows and Unix)
ifeq ($(IS_WINDOWS),)
ifeq ($(OS),Windows_NT)
IS_WINDOWS := true
else
IS_WINDOWS := false
endif
endif

# ---

ifeq ($(strip $(.DEFAULT_GOAL)$(RUST_TARGET_PREFIX)),)
ifeq ($(ROOT_MAKEFILE),$(abspath $(lastword $(MAKEFILE_LIST))))
.DEFAULT_GOAL := $(RUST_TARGET_PREFIX)all
_r_standalone_default := yes
endif
endif

_r_api_dir := $(dir $(lastword $(MAKEFILE_LIST)))
# includes, for optionally-configurable, standalone use
# N.B. The file extension .mk is somewhat standard. The file extension .mak is
# supported for historical reasons, applicable to a specific project.

ifneq ($(words $(PROJECT_ROOT)),1)
ifneq ($(PROJECT_ROOT),$(CURDIR))
$(error Run make from PROJECT_ROOT when the checkout path contains spaces)
endif
-include ./project.mk ./project.mak
-include ./config.mk ./config.mak
else
# optional project-specific (committed) overrides and extensions
-include $(PROJECT_ROOT)/project.mk $(PROJECT_ROOT)/project.mak
# user-specific (uncommitted) overrides and extensions
# N.B. to use this, add the following to .gitignore: /config.mk
#      and, if you use docker, add the following to .dockerignore: config.mk
-include $(PROJECT_ROOT)/config.mk $(PROJECT_ROOT)/config.mak
endif

# ---

# special-case post-include variables

# There is a built-in help target. This variable is to mitigate collisions.
# Setting SKIP_FURTHER_MAKEFILE_HELP=true will disable the help target.
ifeq ($(SKIP_FURTHER_MAKEFILE_HELP),)
SKIP_FURTHER_MAKEFILE_HELP := false
endif

# If set, then ALL targets except:
#  help, h
# will be prefixed with this value.
# If you wish to use this as part of a larger project, you might set this like:
#   RUST_TARGET_PREFIX := rust.
# Within your root Makefile (which would also need to set ROOT_MAKEFILE), or
# within project.mk.
ifeq ($(RUST_TARGET_PREFIX),)
RUST_TARGET_PREFIX :=
RUST_MK_VAR_PREFIX :=
else
# Simply-expand, attempt to ensure value is set consistently, avoid re-eval.
RUST_TARGET_PREFIX := $(RUST_TARGET_PREFIX)
# This is a mitigation for collisions. For use in monorepo multi-lang projects.
# Only applies to certain variables, e.g. CLEAN_PATHS.
RUST_MK_VAR_PREFIX := RUST_
endif
# export the prefixes (normally not necessary, just for sanity)
export RUST_TARGET_PREFIX
export RUST_MK_VAR_PREFIX

# ---


_r_p := $(RUST_TARGET_PREFIX)
_r_v := $(RUST_MK_VAR_PREFIX)
ifeq ($(_r_standalone_default):$(.DEFAULT_GOAL),yes:all)
.DEFAULT_GOAL := $(_r_p)all
endif
ifeq ($(.DEFAULT_GOAL),)
.DEFAULT_GOAL := $(_r_p)all
endif

# intended to be provided on the command line, for certain targets

# Extra Make flags for subdirectories, Cargo arguments and program arguments.
RUN_FLAGS ?=
OPTIONS ?=
ARGS ?=
# Cargo verbosity, empty uses Cargo defaults. O selects a writable output root.
VERBOSE ?=
V ?= $(VERBOSE)
O ?=
# Package slug and artifact kind for single-result queries. Use bin, staticlib,
# cdylib, import, rlib, dylib or proc-macro. RUST_BIN selects one program.
RUST_CRATE ?= $(firstword $(RUST_DEFAULT_SLUGS) $(RUST_CRATE_SLUGS))
RUST_ARTIFACT_KIND ?=
RUST_BIN ?=
# Select tests, benchmarks or an example. Test selectors are mutually exclusive.
RUST_TEST_BIN ?=
RUST_TEST_LIB ?= false
RUST_TEST_DOC ?= false
RUST_TEST_FILTER ?=
RUST_BENCH_NAME ?=
RUST_BENCH_NO_RUN ?= false
RUST_EXAMPLE_NAME ?=
# Textual/agentic doc lookup parameters (ferritin) and rustdoc JSON flags.
RUST_API_MANIFEST ?= $(_r_api_dir)rust-api/Cargo.toml
RUST_API_MODULE ?=
RUST_DOC_ITEM ?=
RUST_DOC_QUERY ?=
RUST_DOC_CRATE ?=
RUST_DOC_ALL ?= false
RUST_DOC_LOCAL ?= false
RUST_DOC_PRIVATE ?= false
# Only the literal false enables a real publish. Dirty trees require opt-in.
RUST_PUBLISH_DRY_RUN ?= true
RUST_ALLOW_DIRTY ?= false
# Explicitly authorize source fixes. Cargo's own VCS checks still apply.
RUST_ALLOW_FIX ?= false
# Only defined variables in this list appear in debug-vars.
$(eval $(_r_v)DEBUG_VARS ?= ROOT_MAKEFILE PROJECT_ROOT PROJECT_NAME IS_WINDOWS RUST_TARGET_PREFIX RUST_MK_VAR_PREFIX MAKEFILE_TARGET_PREFIXES $$(MAKEFILE_TARGET_PREFIXES) RUST_DISCOVERY_BACKEND RUST_WORKSPACE_ROOTS RUST_EXTRA_CRATE_PATHS RUST_CRATE_PATHS_EXCLUDE_PATTERNS RUST_CRATE_PATHS RUST_CRATE_SLUGS RUST_DEFAULT_SLUGS RUST_OUT_DIR RUST_TARGET_DIR RUST_STAGE_DIR RUST_DOC_TOOLCHAIN RUST_DOC_JSON_DIR RUST_TARGET_TRIPLE RUST_TARGET_TRIPLES RUST_PROFILE RUST_BATCH $$(foreach k,$$(_r_exclusions),$$(addsuffix $$k,RUST_CRATE_SLUGS_NO_ RUST_CRATE_SLUGS_EXCL_NO_ RUST_CRATE_SLUGS_INCL_NO_)) $$(foreach v,CLEAN_PATHS ALL_TARGETS BUILD_TARGETS TEST_TARGETS LINT_TARGETS FMT_TARGETS COVER_TARGETS,$$(_r_v)$$v))

# ---

# intended to be configurable via config.mk
# Use project.mk for defaults shared by the project. A .<slug> suffix on a
# command, flag bucket, hook or build setting wins even if explicitly empty.

PROJECT_NAME ?= $(notdir $(PROJECT_ROOT))
# Names of prefix variables to substitute in help.
MAKEFILE_TARGET_PREFIXES ?=
# Executable paths. Keep multi-word driver commands in the command overrides.
CARGO ?= cargo
RUSTC ?= rustc
RUSTUP ?= rustup
FERRITIN ?= ferritin
RUST_CARGO_CMD ?= $(call _r_q,$(call _r_norm,$(CARGO)))
RUST_RUSTC_CMD ?= $(call _r_q,$(call _r_norm,$(RUSTC)))
_r_default_ferritin := $(filter undefined,$(origin RUST_FERRITIN_CMD))
RUST_FERRITIN_CMD ?= $(call _r_q,$(call _r_norm,$(FERRITIN)))
# Discovery and raw metadata use Cargo even if the build driver changes.
RUST_METADATA_CMD ?= $(call _r_q,$(call _r_norm,$(CARGO)))
# Keep Cargo's default target directory unless O or a custom output root is set.
RUST_BUILD_DIR ?= $(if $(O),$(call _r_absolute,$(O)),$(PROJECT_ROOT)/.rust-out)
RUST_OUT_DIR ?= $(RUST_BUILD_DIR)
_r_auto_td := $(filter undefined,$(origin RUST_TARGET_DIR))
RUST_TARGET_DIR ?= $(if $(call _r_custom_out),$(RUST_OUT_DIR)/target)
RUST_STAGE_DIR ?= $(RUST_OUT_DIR)/stage
# Workspace-specific reports and vendored sources, one subdirectory per root.
RUST_METADATA_DIR ?= $(RUST_OUT_DIR)/metadata
# Optional exact path for a single-workspace JSON dump.
RUST_METADATA_FILE ?=
RUST_VENDOR_DIR ?= $(RUST_OUT_DIR)/vendor
RUST_COVERAGE_DIR ?= $(RUST_OUT_DIR)/coverage
RUST_COVERAGE_ALL_CRATES_FILE ?= $(RUST_COVERAGE_DIR)/all.lcov
RUST_DOC_JSON_DIR ?= $(RUST_OUT_DIR)/doc-json
# Pinned optional CLI tools installed via cargo install --root (never mutates PATH or ~/.cargo/bin).
RUST_TOOLS_DIR ?= $(RUST_OUT_DIR)/tools
RUST_TOOL_TOOLCHAIN ?=
RUST_FERRITIN_VERSION ?=
RUST_PUBLIC_API_VERSION ?=
# Single wildcard (%) patterns apply at each directory before descent.
RUST_CRATE_PATHS_EXCLUDE_PATTERNS_DEFAULT ?= %/.git %/target %/vendor %/node_modules %/build %/dist %/.build %/.rust-out %/third_party %/toolchain %/submodules
RUST_CRATE_PATHS_EXCLUDE_PATTERNS ?= $(RUST_CRATE_PATHS_EXCLUDE_PATTERNS_DEFAULT)
# Outer manifests by default. Extras are opt-in individual packages only.
RUST_WORKSPACE_ROOTS ?= $(call _r_search,.)
RUST_EXTRA_CRATE_PATHS ?=
# Set false to disable batching. Set RUST_DEFAULT_SLUGS to replace Cargo defaults.
_r_custom_ops := $(foreach op,BUILD TEST CHECK FMT CLIPPY DOC,$(if $(filter undefined,$(origin RUST_$(op))),,1))
RUST_BATCH ?= $(if $(strip $(_r_custom_ops)),false,true)
RUST_DEFAULT_SLUGS ?= $(_r_defaults)
# A per-crate RUST_DAG__a__b lists slugs to build before a.b.
# Additional file inputs and optional Cargo dep-info for file-producing rules.
RUST_EXTRA_DEPS ?=
RUST_USE_DEP_INFO ?= false
# Rust and Cargo selection. Empty toolchain respects rust-toolchain.toml.
RUST_TOOLCHAIN ?=
RUST_CARGO_CONFIG ?=
RUST_TARGET_TRIPLE ?=
RUST_TARGET_TRIPLES ?=
RUST_TARGET_JSON ?=
# Nightly standard library components, e.g. core,alloc. Use a comma-separated list.
RUST_BUILD_STD ?=
# Empty profile uses each operation's own default. List profile shortcuts explicitly.
RUST_PROFILE ?=
RUST_PROFILES ?=
# Comma-separated rustc library types, or leave empty for Cargo.toml.
RUST_CRATE_TYPE ?=
# Build selection, e.g. --lib, --bins, --examples, --tests, --benches, --all-targets.
RUST_BUILD_TARGETS_FLAGS ?=
# Leave empty to follow Cargo's network and lockfile policy.
RUST_LOCKED ?=
RUST_FROZEN ?=
RUST_OFFLINE ?=
# Feature names, with independent BUILD and TEST settings for extension modules.
RUST_FEATURES ?=
RUST_ALL_FEATURES ?=
RUST_NO_DEFAULT_FEATURES ?=
# BUILD_* and TEST_* inherit the per-crate feature defaults unless overridden.
$(foreach op,BUILD TEST,$(foreach k,FEATURES ALL_FEATURES NO_DEFAULT_FEATURES,$(eval RUST_$(op)_$(k) ?= $$(call _r_get,RUST_$(k),$$1))))
# Runner, JUnit store and lint policy. Use nextest's profile to enable JUnit.
RUST_TEST_RUNNER ?= cargo
RUST_JUNIT_DIR ?=
RUST_DENY_WARNINGS ?= false
# Documentation is headless by default.
RUST_DOC_OPEN ?= false
# Separate nightly toolchain and components for rustdoc JSON and textual API docs.
# Note: ferritin invokes `rustup run nightly` directly and ignores RUST_DOC_TOOLCHAIN.
RUST_DOC_TOOLCHAIN ?= nightly
RUST_DOC_COMPONENTS ?= rust-docs-json
# ferritin format (empty auto-detects agent/tty/plain), prose level (full, brief, none), and item kinds.
RUST_DOC_FORMAT ?=
RUST_DOC_DOCS ?=
RUST_DOC_KIND ?=
RUST_FERRITIN_HOME ?=
# Common flags and extra arguments to each corresponding Cargo subcommand.
RUST_FLAGS ?=
RUST_BUILD_FLAGS ?=
RUST_CHECK_FLAGS ?=
RUST_TEST_FLAGS ?=
RUST_BENCH_FLAGS ?=
RUST_RUN_FLAGS ?=
RUST_FMT_FLAGS ?=
RUST_CLIPPY_FLAGS ?= --all-targets
RUST_DOC_FLAGS ?=
RUST_DOC_JSON_FLAGS ?=
RUST_DOC_RUSTDOC_FLAGS ?=
RUST_DOC_TEXT_FLAGS ?=
RUST_DOC_SEARCH_FLAGS ?=
# Keep diffs compact and insensitive to parameter renames.
RUST_PUBLIC_API_FLAGS ?= $(if $(filter diff,$(firstword $(OPTIONS))),-sss,-v)
RUST_FIX_FLAGS ?=
RUST_COVER_FLAGS ?=
RUST_PACKAGE_FLAGS ?=
RUST_PUBLISH_FLAGS ?=
RUST_UPDATE_FLAGS ?=
RUST_FETCH_FLAGS ?=
RUST_VENDOR_FLAGS ?=
# Callable commands. $1 is the slug, $2 the target or empty, $3 an optional
# list of package slugs for a batch. Commands run from the workspace root.
RUST_BUILD ?= $(call _r_build,$1,$2,$3)
RUST_CHECK ?= $(call _r_op,$1,check,CHECK,$2,$3)
RUST_TEST ?= $(call _r_test,$1,$2,$3)
RUST_BENCH ?= $(call _r_op,$1,bench,BENCH,$2) $(if $(call _r_get,RUST_BENCH_NAME,$1),--bench $(call _r_q,$(call _r_get,RUST_BENCH_NAME,$1))) $(if $(call _r_true,RUST_BENCH_NO_RUN,$1),--no-run) $(call _r_tail)
RUST_RUN ?= $(call _r_op,$1,run,RUN,$2) --bin $(call _r_q,$(call _r_bin,$1)) $(call _r_tail)
RUST_FMT ?= $(call _r_fmt,$1,$3)
RUST_CLIPPY ?= $(call _r_op,$1,clippy,CLIPPY,$2,$3) $(if $(call _r_true,RUST_DENY_WARNINGS,$1),-- -D warnings)
RUST_DOC ?= $(call _r_op,$1,doc,DOC,$2,$3) $(if $(call _r_true,RUST_DOC_OPEN,$1),--open)
RUST_DOC_JSON ?= $(call _r_doc_json,$1,$2,$3)
RUST_DOC_TEXT ?= $(call _r_doc_text,$1,$2)
RUST_DOC_SEARCH ?= $(call _r_doc_search,$1,$2)
RUST_PUBLIC_API ?= $(call _r_public_api,$1,$2)
RUST_FIX ?= $(call _r_op,$1,clippy --fix,FIX,$2)
RUST_COVER ?= $(call _r_op,$1,llvm-cov,COVER,$2)
# Generation and staging hooks run from Make's working directory. File hooks
# write $@.tmp. Set a matching absolute destination for each configured hook.
RUST_GENERATE_CMD ?=
RUST_PRE_BUILD_DEPS ?=
RUST_PRE_BUILD_CMD ?=
RUST_BINDINGS ?=
RUST_BINDINGS_CMD ?=
RUST_FFI_HEADER ?=
RUST_FFI_HEADER_CMD ?=
RUST_PKG_CONFIG ?=
RUST_PKG_CONFIG_CMD ?=
RUST_POST_STAGE_CMD ?=
# Stage selected kinds, optionally rename a single output per slice.
RUST_STAGE_KINDS ?=
RUST_STAGE_NAME ?=
# Use cargo-c for C libraries. Supply its installed file list for uninstall/check.
RUST_CARGO_C ?= false
RUST_CINSTALL_FILES ?=
# Smoke test run after checking the installed paths for a crate.
RUST_INSTALLCHECK_CMD ?=
# GNU installation layout and commands. DESTDIR applies at installation only.
DESTDIR ?=
RUST_INSTALL_PREFIX ?= /usr/local
PREFIX ?= $(RUST_INSTALL_PREFIX)
prefix ?= $(PREFIX)
exec_prefix ?= $(prefix)
bindir ?= $(exec_prefix)/bin
libdir ?= $(exec_prefix)/lib
includedir ?= $(prefix)/include
pkgconfigdir ?= $(libdir)/pkgconfig
INSTALL ?= install
INSTALL_PROGRAM ?= $(INSTALL) -m 755
INSTALL_DATA ?= $(INSTALL) -m 644
STRIP ?= strip
# Per-operation exclusions. Replace the defaults or append individual slugs.
RUST_CRATE_SLUGS_NO_TESTS ?= $(call _r_without,10,1)
RUST_CRATE_SLUGS_NO_BENCH ?= $(RUST_CRATE_SLUGS_NO_TESTS)
RUST_CRATE_SLUGS_NO_BIN ?= $(call _r_missing,bin)
RUST_CRATE_SLUGS_NO_LIB ?= $(call _r_missing,$(_r_libs))
RUST_CRATE_SLUGS_NO_PUBLISH ?= $(call _r_without,8,1)
RUST_CRATE_SLUGS_NO_MIRI ?= $(RUST_CRATE_SLUGS_NO_TESTS)
RUST_CRATE_SLUGS_NO_DOC ?=
RUST_CRATE_SLUGS_NO_FMT ?=
RUST_CRATE_SLUGS_NO_CLIPPY ?=
RUST_CRATE_SLUGS_NO_UPDATE ?=
RUST_CRATE_SLUGS_NO_INSTALL ?=
RUST_CRATE_SLUGS_NO_FIX ?=

# Additional callable commands for format checks, lock checks and examples.
RUST_LINT_FORMAT ?= $(call _r_call,RUST_FMT,$1,$2,$3) --check
RUST_LOCK_CHECK ?= $(call _r_call,RUST_CHECK,$1,$2,$3) $(if $(filter true,$(RUST_LOCKED) $(RUST_FROZEN)),,--locked)
RUST_BUILD_EXAMPLE ?= $(call _r_op,$1,build,BUILD,$2) --example $(call _r_q,$(call _r_example,$1))
RUST_EXAMPLE_RUN ?= $(call _r_op,$1,run,RUN,$2) --example $(call _r_q,$(call _r_example,$1)) $(call _r_tail)
# Optional cargo-c build, installation and test commands.
RUST_CBUILD ?= $(call _r_c,$1,cbuild,$2)
RUST_CINSTALL ?= $(call _r_c,$1,cinstall,$2)
RUST_CTEST ?= $(call _r_c,$1,ctest,$2)

# Extra rustup components, added after resolving the project toolchain.
RUST_COMPONENTS ?= rustfmt clippy
# Set an absolute directory to build and reuse a separate Miri sysroot.
RUST_MIRI_SYSROOT ?=
# Extra arguments for these diagnostics (also settable per slug).
RUST_AUDIT_FLAGS ?=
RUST_DENY_FLAGS ?=
RUST_SEMVER_FLAGS ?=
RUST_MUTANTS_FLAGS ?=
# Executables to probe in addition to cargo, rustc and rustup.
RUST_TOOLS ?= jq python3 python node rustfmt clippy-driver cargo-cbuild cargo-cinstall cargo-ctest cargo-nextest cargo-llvm-cov cargo-miri cargo-mutants cargo-audit cargo-deny cargo-expand cargo-hack cargo-semver-checks cargo-udeps cargo-public-api ferritin cbindgen

# Opt in by path or by unit name with RUST_RUSTC_SOURCE.<unit>.
RUST_SINGLE_FILE_SOURCES ?=
RUST_RUSTC_UNITS ?= $(basename $(notdir $(RUST_SINGLE_FILE_SOURCES)))
# Bare compiler options accept .<unit> overrides. The flags take -L and --extern.
RUST_SINGLE_FILE_EDITION ?= 2021
RUST_RUSTC_CRATE_TYPE ?= lib
RUST_RUSTC_EMIT ?= obj
RUST_RUSTC_LINK_SUFFIX ?=
RUST_RUSTC_FLAGS ?=
RUST_RUSTC_DEPS ?=
RUST_RUSTC_TEST_RUNNER ?=

# configurable, but unlikely to need to be configured

# separates keys and values, see also the map_* functions
MAP_SEPARATOR ?= :
# path separator (/ replacement) for slugs
SLUG_SEPARATOR ?= .
# Explicit extra paths for each cleanup level. Use dedicated generated paths.
$(eval $(_r_v)CLEAN_PATHS ?=)
RUST_DISTCLEAN_PATHS ?=
RUST_MAINTAINER_CLEAN_PATHS ?=
# Report Cargo JSON when extracting files. Use none for conventional paths.
RUST_JSON ?= $(_r_json_parser)

# ---


# Recursive wildcard match function, with support for optional pruning.
#
# Signature: $(call rwildcard,<dir>,<pattern>,[filter-out])
#
# $1: directory to search (requires a trailing slash, e.g., "src/")
# $2: pattern to match (e.g., "*.go")
# $3: (optional) A whitespace-separated list of patterns to $(filter-out ...).
#     Applied to both files and directories, "guarding" further recursion.
rwildcard ?= \
$(call _rwildcard_filter_out,$(wildcard $1$2),$3) \
$(foreach d,\
$(call _rwildcard_filter_out,$(patsubst %/./,%,$(wildcard $1*/./)),$3),\
$(call rwildcard,$d/,$2,$3)\
)
_rwildcard_filter_out ?= $(if $2,$(filter-out $2,$1),$1)

# looks up a value in a map, $1 is the map, $2 is the key associated with the value
map_value_by_key ?= $(patsubst $2$(MAP_SEPARATOR)%,%,$(filter $2$(MAP_SEPARATOR)%,$1))
# looks up a key in a map, $1 is the map, $2 is the value associated with the key
map_key_by_value ?= $(patsubst %$(MAP_SEPARATOR)$2,%,$(filter %$(MAP_SEPARATOR)$2,$1))
# builds a new map, from a set of keys, using a transform function to build values from the keys
# $1 are the keys, $2 is the transform function
map_transform_keys ?= $(foreach v,$1,$v$(MAP_SEPARATOR)$(call $2,$v))
# extracts only the keys from a map variable, $1 is the map variable
map_keys ?= $(foreach v,$1,$(word 1,$(subst $(MAP_SEPARATOR), ,$v)))

# convert a path to a slug, e.g. ./logiface/logrus -> logiface.logrus, with special case for root
slug_transform ?= $(if $(filter .,$1),root,$(subst /,$(SLUG_SEPARATOR),$(patsubst ./%,%,$1)))
# attempts to perform the opposite of slug_parse, note that it may not be possible to recover the original path
slug_parse ?= $(if $(filter root,$1),$(SLUG_SEPARATOR),$(SLUG_SEPARATOR)/$(subst $(SLUG_SEPARATOR),/,$(filter-out root,$1)))

# escaping for use in recipies, e.g.: echo $(call escape_command_arg,$(MESSAGE))
# WARNING: you may get unexpected results under windows, e.g. if MESSAGE is empty, in the above example
# N.B. the cmd.exe-style escaping above is only correct when make.exe routes the
# recipe to cmd.exe. Recipes that also pass a quoted argument (e.g.
# "GO_PACKAGES=$(call go_module_slug_to_packages,$*)") are routed to sh.exe on
# the Windows port when it is available, where the ^-escapes are wrong - on
# Windows with sh.exe installed, avoid shell metacharacters (& | < > ^ %) in
# *_FLAGS values
ifeq ($(IS_WINDOWS),true)
escape_command_arg ?= $(strip $(subst %,%%,$(subst |,^|,$(subst >,^>,$(subst <,^<,$(subst &,^&,$(subst ^,^^,$1)))))))
else
escape_command_arg ?= '$(subst ','\'',$1)'
endif

# append $2 $3 to $1 if $2 is not empty and not found in $1 otherwise resolving to just $1
# $1: The base list
# $2: The item to check for uniqueness
# $3: The value to append alongside $2 (optional)
append_if_missing ?= $(if $(strip $2),$(if $(filter $2,$1),$1,$1 $2 $3),$1)


MAKEFILE_TARGET_PREFIXES := $(strip $(call append_if_missing,$(MAKEFILE_TARGET_PREFIXES),RUST_TARGET_PREFIX))
_r_lparen := (
_r_empty :=
_r_space := $(_r_empty) $(_r_empty)
_r_comma := ,
_r_hash := \#
_r_norm = $(subst \,/,$1)
# Make for Windows can report sh.exe while routing commands through cmd.
_r_cmd := $(and $(filter true,$(IS_WINDOWS)),$(if $(filter 5,$(shell echo "$$((2+3))" && echo ok)),,yes))
_r_null := $(if $(_r_cmd),NUL,/dev/null)
_r_exe := $(if $(filter true,$(IS_WINDOWS)),.exe)
# 3.81 can put short options after --no-print-directory. Check both forms.
_r_mode = $(firstword -$(MAKEFLAGS)) $(filter-out --%,$(filter -%,$(MAKEFLAGS)))
_r_dry = $(or $(findstring n,$(_r_mode)),$(findstring t,$(_r_mode)),$(findstring q,$(_r_mode)))
# '+' passes the jobserver descriptors through. It also overrides -n, -t and -q.
_r_plus = $(if $(_r_dry),,+)
_r_get = $(if $(filter undefined,$(origin $1.$2)),$($1),$($1.$2))
_r_true = $(filter true,$(call _r_get,$1,$2))
_r_call = $(call $(if $(filter undefined,$(origin $1.$2)),$1,$1.$2),$2,$3,$4)
_r_norm_q = '$(subst ','\'',$1)'
_r_q = $(if $(_r_cmd),"$1",$(if $(filter true,$(IS_WINDOWS)),$(call _r_norm_q,$1),$(call escape_command_arg,$1)))
_r_args = $(foreach a,$1,$(call _r_q,$a))
_r_which = $(strip $(shell $(if $(_r_cmd),if exist "$1" (echo $1) else (where "$1" 2>NUL),command -v $(call _r_q,$1) 2>/dev/null)))
_r_need = $(if $(or $(_r_dry),$(call _r_which,$1)),,$(error Missing $1. $2))
_r_sh = $(if $(_r_cmd),$(error $@ needs a POSIX shell. Use MSYS2 or Git Bash))
_r_cd = cd $(if $(_r_cmd),/d) $(call _r_q,$(call _r_norm,$1)) &&
_r_win = $(subst /,\,$1)
_r_mkdir = $(if $(_r_cmd),if not exist "$(call _r_win,$1)\." mkdir "$(call _r_win,$1)",mkdir -p $(call _r_q,$1))
_r_rm = $(if $(_r_cmd),if exist "$(call _r_win,$1)" del /f /q "$(call _r_win,$1)",$(RM) $(call _r_q,$1))
_r_cat = $(if $(_r_cmd),type "$(call _r_win,$1)",cat $(call _r_q,$1))
_r_print = $(if $(_r_cmd),echo$(_r_lparen)$1,printf '%s\n' $(call _r_q,$1))
_r_enc = $(subst $(_r_space),~,$(call _r_norm,$1))
_r_dec = $(subst ~,$(_r_space),$1)
_r_file = $(subst ~,\$(_r_space),$1)
_r_absolute = $(call _r_dec,$(abspath $(call _r_enc,$1)))
_r_root := $(call _r_enc,$(PROJECT_ROOT))
_r_base := $(if $(filter $(_r_root),$(call _r_enc,$(CURDIR))),.,$(_r_root))
_r_abs = $(abspath $(if $(or $(filter /%,$1),$(findstring :/,$1)),$1,$(_r_root)/$1))
_r_rel = $(if $(filter $(_r_root),$1),.,$(if $(filter $(_r_root)/%,$1),$(patsubst $(_r_root)/%,./%,$1),$(if $(filter $(dir $(_r_root))%,$1),$(patsubst $(dir $(_r_root))%,../%,$1),$1)))
_r_custom_out = $(filter-out $(_r_root)/.rust-out,$(call _r_enc,$(RUST_OUT_DIR)))
_r_tc = $(addprefix +,$(call _r_get,RUST_TOOLCHAIN,$1))
_r_config = $(if $(RUST_CARGO_CONFIG),--config $(call _r_q,$(RUST_CARGO_CONFIG)))
_r_cargo = $(call _r_get,RUST_CARGO_CMD,$1) $(call _r_tc,$1) $(_r_config)
_r_policy = $(if $(call _r_true,RUST_FROZEN,$1),--frozen,$(if $(call _r_true,RUST_LOCKED,$1),--locked) $(if $(call _r_true,RUST_OFFLINE,$1),--offline))
_r_verbose = $(if $(filter 0,$(V)),-q,$(if $(filter 1,$(V)),-v,$(if $(filter 2,$(V)),-vv)))
_r_tail = $(if $(strip $1 $(ARGS)),-- $1 $(call _r_args,$(ARGS)))
# Keep each command on its own recipe line, including on Make 3.81.
define _r_nl


endef


# Read Cargo JSON on stdin. Pick a parser once, or set RUST_JSON explicitly.
# For records use | between fields, ~ for a space, and / on every platform.
# Tests, examples and build scripts compile as bins but cannot use cargo run --bin.
_r_json_parser := $(or $(if $(call _r_which,jq),jq),$(if $(call _r_which,python3),python3),$(if $(call _r_which,python),python),$(if $(call _r_which,node),node),$(if $(_r_cmd),$(if $(call _r_which,powershell),powershell),$(if $(call _r_which,awk),awk)),none)
RUST_JSON ?= $(_r_json_parser)
_r_json_suffix = $(if $(filter bin,$1),bin,$(if $(filter staticlib,$1),(^|/)[^/.]+[.](a|lib)$$,$(if $(filter import,$1),[.]dll[.](a|lib)$$,$(if $(filter lib rlib,$1),[.]rlib$$,[.](so|dylib|dll|wasm)$$))))
_r_json = $(call _r_json_read_$(if $(filter python%,$(RUST_JSON)),py,$(RUST_JSON)),$1,$2,$3,$(call _r_json_suffix,$4),$5)
_r_json_script = $(if $(_r_cmd),"$(subst ",\",$1)",$(call _r_q,$1))
_r_json_args = $(call _r_q,$2) $(call _r_q,$3) $(call _r_q,$4)

_r_json_read_jq = jq -er $(if $(filter artifact,$1),-s --arg m $(call _r_q,$2) --arg n $(call _r_q,$3) --arg s $(call _r_q,$4)) $(call _r_json_script,$(_r_json_jq_$1))
_r_json_jq_meta = def pathfix: split([92]|implode)|join("/"); def dir: .manifest_path|pathfix|rtrimstr("/Cargo.toml"); \
. as $$w | (.workspace_root|pathfix) as $$r | [.packages[]|select(dir==$$r)|.id] as $$root | \
(.workspace_default_members // (if ($$root|length)>0 then $$root else .workspace_members end)) as $$d | \
.packages[] as $$p | select(.workspace_members|index($$p.id)) | $$p | \
[$$r,($$w.target_directory|pathfix),dir,.name,.version,(if $$d|index($$p.id) then 1 else 0 end),(.rust_version//"-"), \
(if .publish==[] then 0 else 1 end),([.targets[]|.name as $$n|(.kind + (if .kind[0]|IN("test","example","bench","custom-build") then [] else .crate_types end))[]+"="+$$n]|unique|join(",")), \
(if any(.targets[];.test or .doctest) then 1 else 0 end)]|join([124]|implode)|gsub(" ";"~")
_r_json_jq_artifact = [.[]|select(.reason=="compiler-artifact" and (.manifest_path|split([92]|implode)|join("/"))==$$m and .target.name==$$n and (.profile.test|not) and .target.kind[0]!="example")| \
if $$s=="bin" then .executable//empty else .filenames[]|select(test($$s)) end]|last // error("missing Cargo artifact")|split([92]|implode)|join("/")

_r_json_read_py = $(RUST_JSON) -c $(call _r_json_script,$(_r_json_py_head) $(_r_json_py_$1)) $(if $(filter artifact,$1),$(_r_json_args))
_r_json_py_head = from __future__ import print_function; import sys,json,re; p=lambda x:x.replace(chr(92),'/');
_r_json_py_meta = w=json.load(sys.stdin); r=p(w['workspace_root']); d=lambda x:p(x['manifest_path'])[:-11]; a=w['packages']; \
b=w.get('workspace_default_members',[x['id'] for x in a if d(x)==r] or w['workspace_members']); \
f=lambda t: t['kind']+([] if t['kind'][0] in ('test','example','bench','custom-build') else t['crate_types']); \
[print('|'.join([r,p(w['target_directory']),d(x),x['name'],x['version'],str(int(x['id'] in b)),x.get('rust_version') or '-',str(int(x.get('publish')!=[])), \
','.join(sorted(set(k+'='+t['name'] for t in x['targets'] for k in f(t)))),str(int(any(t.get('test') or t.get('doctest') for t in x['targets'])))]).replace(' ','~')) for x in a if x['id'] in w['workspace_members']]
_r_json_py_artifact = m,n,s=sys.argv[1:]; a=[p(f) for x in map(json.loads,sys.stdin) if x['reason']=='compiler-artifact' and p(x['manifest_path'])==m and x['target']['name']==n and not x['profile']['test'] and 'example' not in x['target']['kind'] for f in ([x['executable']] if s=='bin' else x['filenames']) if f and (s=='bin' or re.search(s,p(f)))]; a or sys.exit('missing Cargo artifact'); print(a[-1])

_r_json_read_node = node -e $(call _r_json_script,$(_r_json_node_head) $(_r_json_node_$1)) $(if $(filter artifact,$1),$(_r_json_args))
_r_json_node_head = const data=require('fs').readFileSync(0,'utf8').trim(),p=x=>x.replace(/\\/g,'/');
_r_json_node_meta = const w=JSON.parse(data),r=p(w.workspace_root),dir=x=>p(x.manifest_path).slice(0,-11),a=w.packages.filter(x=>w.workspace_members.includes(x.id)),b=a.filter(x=>dir(x)==r).map(x=>x.id); \
for(const x of a){let k=new Set;for(let t of x.targets)for(let i of t.kind.concat(['test','example','bench','custom-build'].includes(t.kind[0])?[]:t.crate_types))k.add(i+'='+t.name); \
console.log([r,p(w.target_directory),dir(x),x.name,x.version,+(w.workspace_default_members||(b.length?b:w.workspace_members)).includes(x.id),x.rust_version||'-',+(x.publish==null||x.publish.length>0),Array.from(k).sort().join(','),+x.targets.some(t=>t.test||t.doctest)].join('|').replace(/ /g,'~'))}
_r_json_node_artifact = const [m,n,s]=process.argv.slice(1);let a;for(let x of data.split(/\r?\n/).map(JSON.parse))if(x.reason=='compiler-artifact'&&p(x.manifest_path)==m&&x.target.name==n&&!x.profile.test&&!x.target.kind.includes('example'))for(let f of s=='bin'?[x.executable]:x.filenames)if(f&&(s=='bin'||p(f).match(s)))a=p(f);if(!a)throw Error('missing Cargo artifact');console.log(a)

# A POSIX awk fallback for Cargo's compact one-object-per-line output.
# Index scalar leaves by their path and keep array lengths separately.
_r_json_read_awk = awk $(if $(filter artifact,$1),-v m=$(call _r_q,$2) -v n=$(call _r_q,$3) -v s=$(call _r_q,$4)) $(call _r_json_script,$(_r_json_awk) $(_r_json_awk_$1))
_r_json_awk = function fail(){exit 2} \
function nexttoken(    i,c){while(substr(str,pos,1)~/[[:space:]]/)pos++; c=substr(str,pos++,1); if(c=="")fail(); if(c~/[][{}:,]/)return c; i=pos; \
if(c=="\""){while((c=substr(str,pos++,1))!="\""){if(c=="")fail();if(c=="\\")pos++}return ":" substr(str,i,pos-i-1)} \
while(substr(str,pos,1)~/[[:alnum:].+-]/)pos++;return substr(str,i-1,pos-i+1)} \
function parse(k,v,    i,t,q){if(v!="["&&v!="{"){sub(/^:/,"",v);a[k]=v;return} q=(v=="["?"]":"}"); i=0; t=nexttoken(); \
while(t!=q){if(v=="[")parse(k "/" i,t);else{if(nexttoken()!=":")fail();parse(k "/" substr(t,2),nexttoken())}i++;t=nexttoken();if(t==",")t=nexttoken();else if(t!=q)fail()}len[k]=i} \
function path(x){gsub(/\\\\/,"/",x);return x}function dir(k,    x){x=path(a[k "/manifest_path"]);sub("/Cargo.toml$$","",x);return x} \
{for(i in a)delete a[i];for(i in len)delete len[i];str=$$0;pos=1;parse("",nexttoken())}
_r_json_awk_meta = {r=path(a["/workspace_root"]);for(i=0;i<len["/workspace_members"];i++)member[a["/workspace_members/" i]]=1; \
has=("/workspace_default_members" in len);for(i=0;i<len["/workspace_default_members"];i++)d[a["/workspace_default_members/" i]]=1; \
for(i=0;i<len["/packages"];i++)if(dir("/packages/" i)==r){root=1;roots[a["/packages/" i "/id"]]=1}; \
for(i=0;i<len["/packages"];i++){x="/packages/" i;id=a[x "/id"];if(!member[id])continue; k="";b=0; \
for(j=0;j<len[x "/targets"];j++){t=x "/targets/" j;b=b||a[t "/test"]=="true"||a[t "/doctest"]=="true"; \
for(z=0;z<2;z++){if(z&&a[t "/kind/0"]~/^(example|test|bench|custom-build)$$/)break;u=t (z?"/crate_types":"/kind"); \
for(l=0;l<len[u];l++){v=a[u "/" l] "=" a[t "/name"];if(!index("," k ",","," v ","))k=k (k?",":"") v}}} \
rv=a[x "/rust_version"]; out=r "|" path(a["/target_directory"]) "|" dir(x) "|" a[x "/name"] "|" a[x "/version"] "|" (has?d[id]+0:(!root||roots[id])) "|" (rv&&rv!="null"?rv:"-") "|" (!(x "/publish" in len)||len[x "/publish"]>0) "|" k "|" b; gsub(/ /,"~",out);print out}}
_r_json_awk_artifact = a["/reason"]=="compiler-artifact"&&path(a["/manifest_path"])==m&&a["/target/name"]==n&&a["/profile/test"]!="true"&&a["/target/kind/0"]!="example"{if(s=="bin")f=path(a["/executable"]);else for(i=0;i<len["/filenames"];i++)if(path(a["/filenames/" i])~s)f=path(a["/filenames/" i])} END{if(!f||f=="null"){print "missing Cargo artifact" > "/dev/stderr";exit 2}print f}

# Windows PowerShell reads the pipe explicitly so -Command owns the script.
_r_json_read_powershell = powershell -NoProfile -NonInteractive -Command $(call _r_q,$(_r_json_ps_head) $(_r_json_ps_$1))
_r_json_ps_head = $$ErrorActionPreference='Stop'; function path($$v){$$v.Replace('\','/')}; $$data=[Console]::In.ReadToEnd();
_r_json_ps_meta = $$w=ConvertFrom-Json -InputObject $$data; $$r=path $$w.workspace_root; $$d=$$w.workspace_default_members; \
if($$null -eq $$d){$$d=@($$w.packages | Where-Object {(path $$_.manifest_path) -ceq ($$r+'/Cargo.toml')} | ForEach-Object {$$_.id}); if(!$$d){$$d=$$w.workspace_members}}; \
foreach($$x in $$w.packages){if($$x.id -cnotin $$w.workspace_members){continue}; $$k=@(); $$b=0; \
foreach($$t in $$x.targets){$$z=@($$t.kind);if($$z[0] -notin 'test','example','bench','custom-build'){$$z+=$$t.crate_types}; foreach($$i in $$z){$$k+=$$i+'='+$$t.name}; if($$t.test -or $$t.doctest){$$b=1}}; \
$$v=$$x.rust_version;if(!$$v){$$v='-'}; $$a=$$r,(path $$w.target_directory),((path $$x.manifest_path) -replace '/Cargo.toml$$',''),$$x.name,$$x.version,[int]($$x.id -cin $$d),$$v,[int]($$null -eq $$x.publish -or $$x.publish.Length -gt 0),(($$k | Sort-Object -CaseSensitive -Unique) -join ','),$$b; ($$a -join '|').Replace(' ','~')}
_r_json_ps_artifact = $$m='$(subst ','',$2)'; $$n='$(subst ','',$3)'; $$s='$4'; \
foreach($$line in $$data.Split([char]10)){if(!$$line.Trim()){continue}; $$x=ConvertFrom-Json -InputObject $$line; \
if($$x.reason -eq 'compiler-artifact' -and (path $$x.manifest_path) -eq $$m -and $$x.target.name -ceq $$n -and !$$x.profile.test -and $$x.target.kind[0] -ne 'example'){if($$s -eq 'bin'){if($$x.executable){$$f=path $$x.executable}}else{foreach($$v in $$x.filenames){if((path $$v) -match $$s){$$f=path $$v}}}}};if(!$$f){throw 'missing Cargo artifact'};$$f


# Discover outer manifests first. Do not even descend into a nested Git checkout.
_r_prune := $(RUST_CRATE_PATHS_EXCLUDE_PATTERNS) $(foreach d,$(call _r_enc,$(RUST_OUT_DIR)) $(call _r_enc,$(RUST_TARGET_DIR)) $(call _r_enc,$(RUST_STAGE_DIR)) $(call _r_enc,$(RUST_DOC_JSON_DIR)),$(call _r_rel,$(abspath $d)))
_r_here = $(if $(filter .,$1),$(_r_base),$(if $(filter ./% ../%,$1),$(_r_base)/$(patsubst ./%,%,$1),$1))
_r_dirs = $(filter-out $(_r_prune) $2,$(patsubst $(_r_base)/%/./,./%,$(wildcard $(call _r_file,$(call _r_here,$1))/*/./)))
_r_search = $(if $(wildcard $(call _r_file,$(call _r_here,$1))/Cargo.toml),$1,$(foreach d,$(call _r_dirs,$1),$(if $(wildcard $(call _r_file,$(call _r_here,$d))/.git),,$(call _r_search,$d))))
_r_outer := $(sort $(foreach d,$(RUST_WORKSPACE_ROOTS),$(call _r_abs,$d)))
_r_extra := $(sort $(foreach d,$(RUST_EXTRA_CRATE_PATHS),$(call _r_abs,$d)))
_r_goals := $(patsubst $(_r_p)%,%,$(MAKECMDGOALS))
_r_independent := $(if $(MAKECMDGOALS),$(if $(filter-out help h rustc rustc.% rustc-test rustc-test.% toolchain-% tools,$(_r_goals)),,1))
_r_off := $(or $(_r_dry),$(_r_independent),$(filter none,$(RUST_JSON)),$(if $(call _r_which,$(CARGO)),,1))
_r_slug = $(if $(or $(filter ../% /%,$1),$(findstring :/,$1)),external$(SLUG_SEPARATOR)$(notdir $1),$(call slug_transform,$1))
_r_meta_cmd = $(call _r_cd,$(call _r_dec,$1)) $(RUST_METADATA_CMD) $(call _r_tc,$(call _r_slug,$(call _r_rel,$1))) $(_r_config)
_r_locate = $(or $(patsubst %/Cargo.toml,%,$(call _r_enc,$(shell $(call _r_meta_cmd,$1) locate-project --workspace --message-format plain 2>$(_r_null)))),$1)
_r_main := $(sort $(foreach d,$(_r_outer),$(if $(_r_off),$d,$(call _r_locate,$d))))
_r_roots := $(sort $(_r_main) $(foreach d,$(_r_extra),$(if $(_r_off),$d,$(call _r_locate,$d))))
_r_metadata = $(call _r_meta_cmd,$1) metadata --format-version 1 --no-deps $(call _r_policy,$(call _r_slug,$(call _r_rel,$1)))
_r_read = $(shell $(call _r_metadata,$1) | $(call _r_json,meta))
_r_col = $(word $2,$(subst |, ,$1))
_r_path = $(call _r_rel,$(call _r_col,$1,3))

# Approximate only. Keep virtual manifests out of the package map. Without
# awk use conventional src paths. A real Cargo metadata failure is fatal to
# builds so that malformed workspaces cannot silently lose members.
_r_guess_name = $(if $(and $(if $(_r_cmd),,1),$(call _r_which,awk)),$(shell awk '/^[ \t]*\[/{p=($$0~/^[ \t]*\[package\]/)} p&&/^[ \t]*name[ \t]*=/{split($$0,x,/["\047]/);print x[2];exit}' $(call _r_q,$(call _r_dec,$1)/Cargo.toml)),$(if $(wildcard $(call _r_file,$1)/src/*.rs),$(notdir $1)))
_r_guess = $(if $3,$1|$1/target|$2|$3|-|1|-|$(if $(_r_dry),1,0)|unknown=$3$(if $(wildcard $(call _r_file,$2)/src/lib.rs),$(_r_comma)lib=$(subst -,_,$3))$(if $(wildcard $(call _r_file,$2)/src/main.rs),$(_r_comma)bin=$3)$(subst $(_r_space),,$(foreach b,$(wildcard $(call _r_file,$2)/src/bin/*.rs),$(_r_comma)bin=$(basename $(notdir $b))))|1)
_r_walk_tree = $(foreach m,$(call rwildcard,$(call _r_here,$(call _r_rel,$1))/,Cargo.toml,$(_r_prune)),$(abspath $(call _r_enc,$(patsubst %/Cargo.toml,%,$m))))
_r_walk = $(if $(and $(if $(_r_cmd),,1),$(call _r_which,awk),$(shell awk '/^[ \t]*\[workspace\]/{w=1} END{if(!w)print 1}' $(call _r_q,$(call _r_dec,$1)/Cargo.toml))),$1,$(call _r_walk_tree,$1))
_r_fallback = $(foreach d,$(filter-out $(filter-out $1,$(_r_extra)),$(if $(filter $1,$(_r_extra)),$1,$(call _r_walk,$1))),$(call _r_guess,$1,$d,$(call _r_guess_name,$d)))

# A metadata dump is a separate operation. Stream it directly to disk.
_r_dump := $(if $(filter metadata,$(_r_goals)),$(if $(filter-out metadata,$(_r_goals)),$(error Invoke metadata separately to avoid reading a workspace twice),1))
RUST_DISCOVERY_BACKEND := $(if $(_r_off),manifests,cargo+$(RUST_JSON))
_r_rows :=
_r_bad :=
define _r_discover
$(eval _r_block := $(strip $(if $(_r_off),$(call _r_fallback,$1),$(call _r_read,$1))))
$(if $(_r_block),$(eval _r_rows += $(_r_block)),$(if $(_r_off),,$(eval _r_bad += $1)))
endef
ifeq ($(_r_independent)$(_r_dump),)
$(strip $(foreach d,$(_r_roots),$(call _r_discover,$d)))
endif
_r_blocked = $(if $(filter .,$1),,$(or $(filter $(_r_prune),$1),$(wildcard $(call _r_here,$1)/.git),$(call _r_blocked,$(patsubst %/,%,$(dir $1)))))
_r_accepted = $(or $(filter $(call _r_col,$1,3),$(_r_extra)),$(and $(filter $(call _r_col,$1,1),$(_r_main)),$(filter $(_r_root) $(_r_root)/%,$(call _r_col,$1,3)),$(if $(call _r_blocked,$(call _r_path,$1)),,1)))
_r_rows := $(sort $(foreach r,$(_r_rows),$(if $(call _r_accepted,$r),$r)))
RUST_CRATE_PATHS := $(foreach r,$(_r_rows),$(call _r_path,$r))
_r_map := $(call map_transform_keys,$(RUST_CRATE_PATHS),_r_slug)
rust_crate_path_to_slug = $(call map_value_by_key,$(_r_map),$1)
rust_crate_slug_to_path = $(call map_key_by_value,$(_r_map),$1)
RUST_CRATE_SLUGS := $(foreach d,$(RUST_CRATE_PATHS),$(call rust_crate_path_to_slug,$d))
_r_valid = $(if $(and $(filter 1,$(words $1)),$(filter $(RUST_CRATE_SLUGS),$1)),$1,$(error Unknown Rust crate '$1'. Valid slugs: $(or $(RUST_CRATE_SLUGS),none. Set RUST_WORKSPACE_ROOTS in project.mk)))
rust_crate_slug_to_path_or_error = $(call rust_crate_slug_to_path,$(call _r_valid,$1))
$(foreach s,$(RUST_CRATE_SLUGS),$(if $(word 2,$(call rust_crate_slug_to_path,$s)),$(error Rust slug collision '$s' for $(call rust_crate_slug_to_path,$s))))
ifneq ($(RUST_CRATE_PATHS),$(foreach s,$(RUST_CRATE_SLUGS),$(call rust_crate_slug_to_path,$s)))
$(error Unsupported Rust crate paths: $(RUST_CRATE_PATHS))
endif
ifneq ($(RUST_CRATE_SLUGS),$(foreach d,$(RUST_CRATE_PATHS),$(call rust_crate_path_to_slug,$d)))
$(error Unsupported Rust crate slugs: $(RUST_CRATE_SLUGS))
endif
$(foreach c,~ % : | $(_r_hash) = ; * ? [ ] !,$(if $(findstring $c,$(subst :/,/,$(RUST_CRATE_PATHS))),$(error Unsupported '$c' in $(RUST_CRATE_PATHS))))
$(foreach r,$(_r_rows),$(eval _r_row.$(call rust_crate_path_to_slug,$(call _r_path,$r)) := $r))
_r_field = $(call _r_col,$(_r_row.$1),$2)
_r_dir = $(call _r_dec,$(call _r_field,$1,3))
_r_ws = $(call _r_dec,$(call _r_field,$1,1))
_r_wkey = $(call _r_slug,$(call _r_rel,$(call _r_field,$1,1)))
_r_peers = $(strip $(foreach s,$2,$(if $(filter $(call _r_field,$1,1),$(call _r_field,$s,1)),$s)))
_r_firsts = $(strip $(foreach s,$1,$(if $(filter $s,$(firstword $(call _r_peers,$s,$1))),$s)))
_r_td = $(if $(RUST_TARGET_DIR),$(call _r_absolute,$(RUST_TARGET_DIR))$(if $(and $(word 2,$(_r_roots)),$(_r_auto_td),$(_r_custom_out)),/$(call _r_wkey,$1)),$(call _r_dec,$(call _r_field,$1,2)))
_r_defaults := $(strip $(foreach s,$(RUST_CRATE_SLUGS),$(if $(and $(filter 1,$(call _r_field,$s,6)),$(filter-out $(_r_extra),$(call _r_field,$s,3))),$s)))
_r_leaders := $(call _r_firsts,$(RUST_DEFAULT_SLUGS))
_r_all_ws := $(call _r_firsts,$(RUST_CRATE_SLUGS))
_r_names := $(foreach s,$(RUST_CRATE_SLUGS),$(call _r_field,$s,4))
rust_crate_slug_to_package = $(call _r_field,$(call _r_valid,$1),4)$(if $(and $(filter-out -,$(call _r_field,$1,5)),$(word 2,$(filter $(call _r_field,$1,4),$(_r_names)))),@$(call _r_field,$1,5))
rust_target_names = $(sort $(foreach k,$2,$(patsubst $k=%,%,$(filter $k=%,$(subst $(_r_comma), ,$(call _r_field,$(call _r_valid,$1),9))))))
rust_target_kinds = $(sort $(foreach t,$(subst $(_r_comma), ,$(call _r_field,$(call _r_valid,$1),9)),$(firstword $(subst =, ,$t))))
_r_libs := lib rlib dylib cdylib staticlib proc-macro
rust_library_name = $(or $(firstword $(call rust_target_names,$1,$(_r_libs))),$(subst -,_,$(call _r_field,$1,4)))
_r_bins = $(call rust_target_names,$1,bin)
_r_bin = $(or $(call _r_get,RUST_BIN,$1),$(if $(word 2,$(call _r_bins,$1)),$(error Set RUST_BIN.$1 to one of: $(call _r_bins,$1))),$(firstword $(call _r_bins,$1)),$(error No binary for $1. Set RUST_BIN.$1))
_r_without = $(foreach s,$(RUST_CRATE_SLUGS),$(if $(filter-out $2,$(call _r_field,$s,$1)),$s))
_r_missing = $(foreach s,$(RUST_CRATE_SLUGS),$(if $(call rust_target_names,$s,$1),,$s))
_r_exclusions := TESTS BENCH BIN LIB DOC FMT CLIPPY UPDATE PUBLISH MIRI INSTALL FIX
$(foreach k,$(_r_exclusions),$(eval RUST_CRATE_SLUGS_EXCL_NO_$k := $(filter-out $(RUST_CRATE_SLUGS_NO_$k),$(RUST_CRATE_SLUGS)))$(eval RUST_CRATE_SLUGS_INCL_NO_$k := $(filter $(RUST_CRATE_SLUGS_NO_$k),$(RUST_CRATE_SLUGS))))
_r_require := $(_r_p)_require-crates
_r_check = $(if $(_r_bad),$(error Cargo metadata failed for $(_r_bad). Check the manifests and selected toolchain))$(if $(RUST_CRATE_SLUGS),,$(error No Rust packages. Set RUST_WORKSPACE_ROOTS or RUST_EXTRA_CRATE_PATHS in project.mk))
ifneq ($(filter all check build cargo-check test,$(_r_goals)),)
$(_r_check)
endif
.PHONY: $(_r_require)
$(_r_require):
	@$(_r_check)$(if $(strip $(RUST_DEFAULT_SLUGS)),,$(error No default packages. Set RUST_DEFAULT_SLUGS in project.mk))


# Cargo option builders. Pass slug, operation, optional target and package list.
# The final argument to rust_cargo_flags can redirect a single build cache.
_r_target = $(or $(call _r_get,RUST_TARGET_JSON,$1),$(call _r_get,RUST_TARGET_TRIPLE,$1))
_r_matrix = $(or $(call _r_get,RUST_TARGET_TRIPLES,$1),$(call _r_target,$1),native)
_r_actual = $(filter-out native,$1)
_r_profile = $(or $(_r_prof),$(call _r_get,RUST_PROFILE,$1))
_r_type = $(call _r_get,RUST_CRATE_TYPE,$1)
_r_target_flags = $(if $1,--target $(call _r_q,$(if $(filter %.json,$1),$(call _r_absolute,$1),$1))) $(if $(call _r_get,RUST_BUILD_STD,$2),-Zbuild-std=$(call _r_get,RUST_BUILD_STD,$2))
_r_features = $(call _r_features_for,$1,$(if $(filter TEST BENCH COVER,$2),TEST,BUILD))
_r_features_for = $(if $(call _r_call,RUST_$2_FEATURES,$1),--features $(call _r_q,$(call _r_call,RUST_$2_FEATURES,$1))) $(if $(filter true,$(call _r_call,RUST_$2_ALL_FEATURES,$1)),--all-features) $(if $(filter true,$(call _r_call,RUST_$2_NO_DEFAULT_FEATURES,$1)),--no-default-features)
_r_packages = $(foreach s,$(or $2,$1),-p $(call _r_q,$(call rust_crate_slug_to_package,$s)))
_r_manifest = --manifest-path $(call _r_q,$(call _r_dir,$1)/Cargo.toml)
_r_cache = $(if $(or $2,$(RUST_TARGET_DIR)),--target-dir $(call _r_q,$(or $2,$(call _r_td,$1))))
_r_flags = $(call _r_args,$(call _r_get,RUST_FLAGS,$1) $(call _r_get,RUST_$2_FLAGS,$1) $(OPTIONS))
rust_cargo_flags = $(call _r_manifest,$1) $(call _r_packages,$1,$4) $(if $(filter-out COVER,$2),$(call _r_cache,$1,$5)) \
$(call _r_target_flags,$(or $3,$(call _r_target,$1)),$1) $(if $(call _r_profile,$1),$(if $(call _r_isnext,$1,$2),--cargo-profile,--profile) $(call _r_q,$(call _r_profile,$1))) \
$(call _r_features,$1,$2) $(call _r_policy,$1) $(if $(call _r_isnext,$1,$2),$(_r_nextverb),$(_r_verbose)) $(call _r_flags,$1,$2)
_r_op = $(call _r_cargo,$1) $2 $(call rust_cargo_flags,$1,$3,$4,$5)
_r_build = $(if $(call _r_type,$1),$(call _r_op,$1,rustc,BUILD,$2) --lib --crate-type=$(call _r_q,$(call _r_type,$1)),$(call _r_op,$1,build,BUILD,$2,$3) $(call _r_args,$(call _r_get,RUST_BUILD_TARGETS_FLAGS,$1)))
_r_fmt = $(call _r_cargo,$1) fmt $(call _r_manifest,$1) $(foreach s,$(or $2,$1),-p $(call _r_field,$s,4)) $(call _r_args,$(call _r_get,RUST_FMT_FLAGS,$1) $(OPTIONS))
_r_runner = $(call _r_get,RUST_TEST_RUNNER,$1)
_r_test_select = $(if $(call _r_true,RUST_TEST_LIB,$1),--lib) $(if $(call _r_true,RUST_TEST_DOC,$1),--doc) $(if $(call _r_get,RUST_TEST_BIN,$1),--test $(call _r_q,$(call _r_get,RUST_TEST_BIN,$1)))
# Nextest distinguishes Cargo profiles from test profiles. Give it a private
# store. Repository configuration takes precedence over tool defaults.
_r_nextdir = $(call _r_absolute,$(RUST_OUT_DIR))/logs/nextest
_r_nextconf = ($(call _r_mkdir,$(_r_nextdir))) && $(call _r_print,store.dir = "$(_r_nextdir)") >"$1.toml" && $(if $(RUST_JUNIT_DIR),$(call _r_print,profile.default.junit.path = "$(call _r_absolute,$(RUST_JUNIT_DIR))/$(notdir $(call _r_enc,$1)).xml") >>"$1.toml" &&)
_r_next = $(call _r_need,cargo-nextest,cargo install cargo-nextest --locked)$(if $(call _r_true,RUST_TEST_DOC,$1),$(error Use RUST_TEST_RUNNER=cargo for doctests))$(call _r_nextconf,$4) $(call _r_cargo,$1) nextest run --tool-config-file "rust-mk:$4.toml" $(_r_config) $(call rust_cargo_flags,$1,TEST,$2,$3)
_r_test = $(if $(filter nextest,$(call _r_runner,$1)),$(call _r_next,$1,$2,$3,$(_r_nextdir)/$1$(if $2,-$(call _r_triple,$2))),$(if $(filter cargo,$(call _r_runner,$1)),$(call _r_op,$1,test,TEST,$2,$3),$(error RUST_TEST_RUNNER must be cargo or nextest))) $(call _r_test_select,$1) $(call _r_tail,$(if $(RUST_TEST_FILTER),$(call _r_q,$(RUST_TEST_FILTER))))
_r_isnext = $(and $(filter TEST,$2),$(filter nextest,$(call _r_runner,$1)))
_r_nextverb = $(if $(filter 0,$(V)),--cargo-quiet,$(if $(filter 1 2,$(V)),--cargo-verbose $(if $(filter 2,$(V)),--cargo-verbose)))

_r_require_cargo = $(_r_check)$(call _r_need,$(CARGO),install Cargo and rustc with rustup)
_r_component = $(if $(or $(_r_dry),$(shell $(call _r_cd,$(call _r_ws,$1)) $(call _r_cargo,$1) $2 --version 2>$(_r_null))),,$(error Run $(strip rustup $(call _r_tc,$1) component add $3)))
# Check the selected sysroot for cross std only when the target is managed by
# rustup. Custom sysroots, JSON targets and build-std are owned by the caller.
_r_build_std_check = $(if $(and $(call _r_get,RUST_BUILD_STD,$1),$(if $(_r_dry),,yes)),$(call _r_nightly_check,$1,build-std)$(if $(wildcard $(call _r_file,$(call _r_enc,$(shell $(call _r_cd,$(call _r_ws,$1)) $(call _r_q,$(RUSTC)) $(call _r_tc,$1) --print sysroot 2>$(_r_null))))/lib/rustlib/src/rust/library/core/Cargo.toml),,$(error Run $(strip rustup $(call _r_tc,$1) component add rust-src))))
_r_std_check = $(call _r_build_std_check,$1)$(if $(or $(_r_dry),$(filter native host-tuple %.json,$2),$(call _r_get,RUST_BUILD_STD,$1),$(if $(call _r_which,$(RUSTUP)),,1)),,$(call _r_std_list,$1,$2,$(shell $(call _r_cd,$(call _r_ws,$1)) $(call _r_q,$(RUSTUP)) $(call _r_tc,$1) target list --installed 2>$(_r_null))))
_r_std_list = $(if $(and $3,$(filter-out $3,$2),$(filter $2,$(shell $(call _r_cd,$(call _r_ws,$1)) $(call _r_q,$(RUSTUP)) $(call _r_tc,$1) target list 2>$(_r_null)))),$(error Run $(strip rustup $(call _r_tc,$1) target add $2)))
_r_guard = $(if $(filter FMT LINT_FORMAT,$2),$(call _r_component,$1,fmt,rustfmt))$(if $(filter CLIPPY FIX,$2),$(call _r_component,$1,clippy,clippy))$(if $(filter FIX,$2),$(if $(call _r_true,RUST_ALLOW_FIX,$1),,$(error Inspect the working tree and set RUST_ALLOW_FIX=true)))
_r_exec = $(_r_require_cargo)$(call _r_guard,$1,$2)$(foreach t,$(if $(filter FMT LINT_FORMAT,$2),native,$(call _r_matrix,$1)),$(_r_plus)$(if $(filter-out FMT LINT_FORMAT,$2),$(call _r_std_check,$1,$t))$(call _r_cd,$(call _r_ws,$1)) $(call _r_call,RUST_$2,$1,$(call _r_actual,$t),$3)$(_r_nl))
_r_example = $(or $(call _r_get,RUST_EXAMPLE_NAME,$1),$(if $(word 2,$(call rust_target_names,$1,example)),$(error Set RUST_EXAMPLE_NAME to one of $(call rust_target_names,$1,example))),$(firstword $(call rust_target_names,$1,example)),$(error No example in $1))

# Cargo owns fingerprints, so its command targets are phony. Batch compatible
# siblings into one invocation with explicit -p arguments for default members.
_r_dag = $(RUST_DAG__$(subst .,__,$1))
_r_deps = $(foreach d,$(call _r_dag,$1),$(_r_p)build.$(call _r_valid,$d))
_r_overrides := $(filter RUST_%,$(.VARIABLES))
_r_split = $(strip $(foreach s,$1,$(call _r_dag,$s) $(filter %.$s,$(_r_overrides))))
_r_group = $(call _r_peers,$1,$(RUST_DEFAULT_SLUGS))
_r_can_batch = $(and $(filter true,$(RUST_BATCH)),$(word 2,$(call _r_group,$1)),$(if $(strip $(RUST_CRATE_TYPE) $(call _r_split,$(call _r_group,$1))),,1))
_r_batches := $(foreach s,$(_r_leaders),$(if $(call _r_can_batch,$s),$s))
_r_solo := $(filter-out $(foreach s,$(_r_batches),$(call _r_group,$s)),$(RUST_DEFAULT_SLUGS))
_r_select = $(if $2,$(filter-out $(RUST_CRATE_SLUGS_NO_$2),$1),$1)
_r_list = $(addprefix $(_r_p)$1.,$2)
_r_jobs = $(call _r_list,$1,$(call _r_select,$(_r_solo),$2)) $(foreach s,$(_r_batches),$(if $(strip $(call _r_select,$(call _r_group,$s),$2)),$(_r_p)_batch-$1.$s))
_r_pre = $(call _r_list,_pre,$1)
_r_skip = $(call _r_print,Skipping $1 for $2)
_r_gate = $(if $(and $3,$(filter $1,$(RUST_CRATE_SLUGS_NO_$3))),$(call _r_skip,$2,$1),$(call _r_exec,$1,$2))
# $1 public verb, $2 command suffix, $3 exclusion, $4 batch, $5 build dependencies.
define _r_rules
$(eval $(_r_v)$2_TARGETS := $(if $4,$(call _r_jobs,$1,$3),$(call _r_list,$1,$(call _r_select,$(RUST_DEFAULT_SLUGS),$3))))
.PHONY: $(_r_p)$1 $(call _r_list,$1,$(RUST_CRATE_SLUGS))
$(_r_p)$1: $(_r_require) $($(_r_v)$2_TARGETS)
$(foreach s,$(RUST_CRATE_SLUGS),$(eval $(_r_p)$1.$s: $(if $5,$(call _r_pre,$s) $(call _r_deps,$s))))
$(call _r_list,$1,$(RUST_CRATE_SLUGS)): $(_r_p)$1.%:
	@$$(call _r_gate,$$*,$2,$3)
$(if $4,$(foreach s,$(_r_batches),$(eval $(call _r_batch_rule,$s,$1,$2,$3,$5))))
endef
define _r_batch_rule
.PHONY: $(_r_p)_batch-$2.$1
$(_r_p)_batch-$2.$1: $(if $5,$(call _r_pre,$(call _r_group,$1)))
	@$$(call _r_exec,$1,$3,$(call _r_select,$(call _r_group,$1),$4))
endef


##@ [Rust] Standard Targets

.PHONY: $(_r_p)all $(_r_p)check $(_r_p)html $(_r_p)dist
$(RUST_TARGET_PREFIX)all: $(_r_require) ## Build first, then lint and test each selected package or batch.
$(RUST_TARGET_PREFIX)check: $(_r_p)all ## Run the complete uninstalled verification suite.
$(RUST_TARGET_PREFIX)html: $(_r_p)doc ## Generate HTML documentation.
$(RUST_TARGET_PREFIX)dist: $(_r_p)package ## Prepare source archives.

# Protect source and parent directories, including when invoked from elsewhere.
_r_safe = $(if $(or $(if $(strip $1),,1),$(filter / %: %:/ $(_r_root) $(call _r_enc,$(CURDIR)) $(foreach r,$(_r_rows),$(call _r_col,$r,3) $(call _r_col,$r,1)),$(abspath $(call _r_enc,$1))),$(filter $(abspath $(call _r_enc,$1))/%,$(_r_root)),$(wildcard $(call _r_file,$(call _r_enc,$1))/.git)), $(error Refusing to clean '$1'))
_r_delete = $(call _r_safe,$1)$(if $(_r_cmd),if exist "$(call _r_win,$1)\." (rmdir /s /q "$(call _r_win,$1)") else ($(call _r_rm,$1)),rm -rf -- $(call _r_q,$1))
_r_remove_list = $(foreach f,$1,$(call _r_delete,$(call _r_dec,$f))$(_r_nl))
_r_most = $(call _r_enc,$(RUST_COVERAGE_DIR)) $(call _r_enc,$(RUST_OUT_DIR)/logs)
_r_clean = $(call _r_enc,$(RUST_OUT_DIR)/rustc) $(call _r_enc,$(RUST_OUT_DIR)/records) $(call _r_enc,$(RUST_OUT_DIR)/doc-cache) $(if $(filter $(abspath $(call _r_enc,$(RUST_OUT_DIR)/doc-json)),$(abspath $(call _r_enc,$(RUST_DOC_JSON_DIR)))),$(call _r_enc,$(RUST_DOC_JSON_DIR))) $(if $(filter $(call _r_enc,$(RUST_OUT_DIR)/stage),$(call _r_enc,$(RUST_STAGE_DIR))),$(call _r_enc,$(RUST_STAGE_DIR))) $(_r_generated) $($(_r_v)CLEAN_PATHS)
_r_dist = $(call _r_enc,$(RUST_METADATA_FILE)) $(call _r_enc,$(RUST_METADATA_DIR)) $(call _r_enc,$(RUST_VENDOR_DIR)) $(if $(filter $(abspath $(call _r_enc,$(RUST_OUT_DIR)/tools)),$(abspath $(call _r_enc,$(RUST_TOOLS_DIR)))),$(call _r_enc,$(RUST_TOOLS_DIR))) $(RUST_DISTCLEAN_PATHS)
# Refuse a non-empty target directory with no evidence that Cargo owns it.
_r_cache_guard = $(if $(and $(wildcard $1/*),$(if $(wildcard $1/.rustc_info.json $1/CACHEDIR.TAG $1/*/.cargo-lock $1/*/*/.cargo-lock $1/doc/.lock),,1)),$(error Refusing cargo clean in unrecognized nonempty directory $1))
_r_clean_ws = $(call _r_safe,$(call _r_td,$1))$(call _r_cache_guard,$(call _r_file,$(call _r_enc,$(call _r_td,$1))))$(call _r_cd,$(call _r_ws,$1)) $(call _r_cargo,$1) clean $(call _r_cache,$1) $(call _r_args,$(OPTIONS))
.PHONY: $(addprefix $(_r_p),mostlyclean clean distclean maintainer-clean)
$(RUST_TARGET_PREFIX)mostlyclean: ## Remove coverage and logs, retaining the Cargo cache.
	@$(call _r_remove_list,$(_r_most))
$(RUST_TARGET_PREFIX)clean: ## Clean each workspace once and remove Rust outputs.
$(RUST_TARGET_PREFIX)distclean: ## Also remove vendored sources and metadata.
$(RUST_TARGET_PREFIX)maintainer-clean: ## Also remove configured regenerable maintainer files.
$(_r_p)clean $(_r_p)distclean $(_r_p)maintainer-clean:
	@$(if $(filter $(_r_p)maintainer-clean,$@),$(call _r_print,This command is intended for maintainers to use$(subst x,;,x) it)$(_r_nl)$(call _r_print,deletes files that may need special tools to rebuild.))
	@$(if $(_r_bad),$(_r_check))$(foreach s,$(_r_all_ws),$(call _r_clean_ws,$s)$(_r_nl))
	@$(call _r_remove_list,$(_r_most) $(_r_clean) $(if $(filter-out $(_r_p)clean,$@),$(_r_dist)) $(if $(filter $(_r_p)maintainer-clean,$@),$(RUST_MAINTAINER_CLEAN_PATHS)))

# Installation rules are attached to the real stage outputs below.
.PHONY: $(addprefix $(_r_p),install installdirs install-strip uninstall installcheck)
$(RUST_TARGET_PREFIX)installdirs: ## Create GNU installation directories under DESTDIR.
	@$(foreach v,bindir libdir includedir pkgconfigdir,$(call _r_mkdir,$(DESTDIR)$($v))$(_r_nl))
$(RUST_TARGET_PREFIX)install: $(_r_require) $(call _r_list,install,$(RUST_DEFAULT_SLUGS)) ## Install native deliverables or delegate C libraries to cargo-c.
$(RUST_TARGET_PREFIX)install-strip: $(_r_require) $(call _r_list,install-strip,$(RUST_DEFAULT_SLUGS)) ## Strip installed copies only.
$(RUST_TARGET_PREFIX)uninstall: $(_r_require) $(call _r_list,uninstall,$(RUST_DEFAULT_SLUGS)) ## Remove files for this installation layout.
$(RUST_TARGET_PREFIX)installcheck: $(_r_require) $(call _r_list,installcheck,$(RUST_DEFAULT_SLUGS)) ## Check installed files without rebuilding them.


##@ [Rust] Crate Targets

##+ $(RUST_TARGET_PREFIX)build: Compile packages together or select build.<slug>. Use RUST_BUILD_TARGETS_FLAGS to select Cargo targets.
$(eval $(call _r_rules,build,BUILD,,batch,pre))
##+ $(RUST_TARGET_PREFIX)cargo-check: Check default packages without code generation.
##+ $(RUST_TARGET_PREFIX)check.<slug>: Run cargo check for one package.
$(eval $(call _r_rules,cargo-check,CHECK,,batch,pre))
##+ $(RUST_TARGET_PREFIX)test: Run tests, optionally select RUST_TEST_BIN and RUST_TEST_FILTER. Accepts .<slug>.
$(eval $(call _r_rules,test,TEST,TESTS,batch,pre))
##+ $(RUST_TARGET_PREFIX)bench: Run benchmarks or set RUST_BENCH_NO_RUN=true to compile only. Accepts .<slug>.
$(eval $(call _r_rules,bench,BENCH,BENCH,,pre))
##+ $(RUST_TARGET_PREFIX)fmt: Apply rustfmt. Accepts .<slug>.
$(eval $(call _r_rules,fmt,FMT,FMT,batch))
##+ $(RUST_TARGET_PREFIX)lint-format: Check formatting without editing files. Accepts .<slug>.
$(eval $(call _r_rules,lint-format,LINT_FORMAT,FMT,batch))
##+ $(RUST_TARGET_PREFIX)clippy: Run Clippy. Accepts .<slug>.
$(eval $(call _r_rules,clippy,CLIPPY,CLIPPY,batch,pre))
##+ $(RUST_TARGET_PREFIX)fix: Apply Clippy suggestions with RUST_ALLOW_FIX=true. Accepts .<slug>.
$(eval $(call _r_rules,fix,FIX,FIX,,pre))
##+ $(RUST_TARGET_PREFIX)doc: Run rustdoc, optionally with RUST_DOC_OPEN=true. Accepts .<slug>.
$(eval $(call _r_rules,doc,DOC,DOC,batch,pre))
##+ $(RUST_TARGET_PREFIX)lock-check: Check with a locked dependency graph. Accepts .<slug>.
$(eval $(call _r_rules,lock-check,LOCK_CHECK,,batch,pre))
##+ $(RUST_TARGET_PREFIX)example: Build RUST_EXAMPLE_NAME. Accepts .<slug>.
$(eval $(call _r_rules,example,BUILD_EXAMPLE,,,pre))
##+ $(RUST_TARGET_PREFIX)example-run: Run RUST_EXAMPLE_NAME with ARGS. Accepts .<slug>.
$(eval $(call _r_rules,example-run,EXAMPLE_RUN,,,pre))
##+ $(RUST_TARGET_PREFIX)bin-run: Run RUST_BIN with ARGS. Accepts .<slug>.
$(eval $(call _r_rules,bin-run,RUN,BIN,,pre))
.PHONY: $(_r_p)run $(_r_p)run-example $(_r_p)format $(_r_p)lint $(_r_p)generate
$(RUST_TARGET_PREFIX)run: $(_r_p)bin-run.$(RUST_CRATE) ## Run one binary by RUST_CRATE and RUST_BIN.
$(RUST_TARGET_PREFIX)run-example: $(_r_p)example-run.$(RUST_CRATE) ## Run a selected example.
$(RUST_TARGET_PREFIX)format: $(_r_p)fmt ## Alias for fmt.
$(RUST_TARGET_PREFIX)lint: $(_r_p)lint-format $(_r_p)clippy ## Check formatting and lint.
$(RUST_TARGET_PREFIX)generate: $(_r_require) $(call _r_list,generate,$(RUST_DEFAULT_SLUGS)) ## Run project generators.
##+ $(RUST_TARGET_PREFIX)generate.<slug>: Run the configured generator.
##+ $(RUST_TARGET_PREFIX)format.<slug>: Apply rustfmt to one package.
##+ $(RUST_TARGET_PREFIX)lint.<slug>: Check formatting and lint a package.
##+ $(RUST_TARGET_PREFIX)build.<slug>.<profile>: Build a profile listed in RUST_PROFILES.
define _r_alias
.PHONY: $(addprefix $(_r_p),check.$1 format.$1 lint.$1 generate.$1 _pre.$1)
$(_r_p)check.$1: $(_r_p)cargo-check.$1
$(_r_p)format.$1: $(_r_p)fmt.$1
$(_r_p)lint.$1: $(_r_p)lint-format.$1 $(_r_p)clippy.$1
$(_r_p)_pre.$1: $(call _r_get,RUST_PRE_BUILD_DEPS,$1)
	@$$(call _r_call,RUST_PRE_BUILD_CMD,$1)
$(_r_p)generate.$1: $(call _r_get,RUST_PRE_BUILD_DEPS,$1)
	@$$(or $$(call _r_call,RUST_GENERATE_CMD,$1),$$(call _r_call,RUST_PRE_BUILD_CMD,$1),$$(call _r_skip,generate,$1))
endef
define _r_shortcut
$(if $(filter $1.$2,$(RUST_CRATE_SLUGS)),$(error Build shortcut conflicts with crate $1.$2))
.PHONY: $(_r_p)build.$1.$2
$(_r_p)build.$1.$2: _r_prof := $2
$(_r_p)build.$1.$2: $(call _r_pre,$1) $(call _r_deps,$1)
	@$$(call _r_exec,$1,BUILD)
endef
$(foreach s,$(RUST_CRATE_SLUGS),$(eval $(call _r_alias,$s))$(foreach f,$(RUST_PROFILES),$(eval $(call _r_shortcut,$s,$f))))
# Depend on the actual build target so extensions of build.<slug> participate.
# Test and lint can run concurrently after the corresponding build.
define _r_suite
.PHONY: $(addprefix $(_r_p)$3,_all__lint.$1 _all__test.$1 all.$1)
$(_r_p)$3all.$1: $(_r_p)$3_all__lint.$1 $(_r_p)$3_all__test.$1
$(_r_p)$3_all__lint.$1: $(_r_p)$3build.$1
	@$$(if $$(strip $$(call _r_select,$2,FMT)),$$(call _r_exec,$1,LINT_FORMAT,$$(call _r_select,$2,FMT)))
	@$$(if $$(strip $$(call _r_select,$2,CLIPPY)),$$(call _r_exec,$1,CLIPPY,$$(call _r_select,$2,CLIPPY)))
$(_r_p)$3_all__test.$1: $(_r_p)$3build.$1
	@$$(if $$(strip $$(call _r_select,$2,TESTS)),$$(call _r_exec,$1,TEST,$$(call _r_select,$2,TESTS)))
endef
##+ $(RUST_TARGET_PREFIX)all.<slug>: Build one package, then lint and test it.
$(foreach s,$(RUST_CRATE_SLUGS),$(eval $(call _r_suite,$s,$s)))
$(foreach s,$(_r_batches),$(eval $(call _r_suite,$s,$(call _r_group,$s),_batch-)))
$(eval $(_r_v)ALL_TARGETS := $(call _r_jobs,all))
$(eval $(_r_v)LINT_TARGETS := $(call _r_list,lint,$(RUST_DEFAULT_SLUGS)))
$(_r_p)all: $($(_r_v)ALL_TARGETS)

# Lockfiles are shared. One writer per workspace for aggregate operations.
_r_updates := $(call _r_firsts,$(call _r_select,$(RUST_DEFAULT_SLUGS),UPDATE))
_r_workspace_cmd = $(_r_require_cargo)$(call _r_cd,$(call _r_ws,$1)) $(call _r_cargo,$1) $2 $(call _r_policy,$1) $(_r_verbose) $(call _r_flags,$1,$3)
_r_archive = $(_r_require_cargo)$(if $(filter --allow-dirty,$(OPTIONS) $(call _r_get,RUST_FLAGS,$1) $(call _r_get,RUST_$3_FLAGS,$1)),$(error Use RUST_ALLOW_DIRTY=true))$(call _r_cd,$(call _r_ws,$1)) $(call _r_cargo,$1) $2 $(call _r_manifest,$1) $(call _r_packages,$1) $(call _r_cache,$1) $(call _r_target_flags,$(call _r_target,$1),$1) $(call _r_features,$1,BUILD) $(call _r_policy,$1) $(if $(call _r_true,RUST_ALLOW_DIRTY,$1),--allow-dirty) $(if $(filter publish,$2),$(if $(and $(filter 1,$(words $(RUST_PUBLISH_DRY_RUN))),$(filter false,$(RUST_PUBLISH_DRY_RUN))),,--dry-run)) $(call _r_flags,$1,$3)
.PHONY: $(addprefix $(_r_p),update lock-update fetch vendor package metadata)
$(RUST_TARGET_PREFIX)update: $(_r_require) $(call _r_list,update,$(_r_updates)) ## Update dependencies once per writable workspace.
$(RUST_TARGET_PREFIX)lock-update: $(_r_p)update ## Alias for update.
$(RUST_TARGET_PREFIX)fetch: $(_r_require) $(call _r_list,fetch,$(_r_leaders)) ## Fetch locked dependencies when RUST_LOCKED=true.
$(RUST_TARGET_PREFIX)vendor: $(_r_require) $(call _r_list,vendor,$(_r_leaders)) ## Vendor dependencies and print source configuration.
$(RUST_TARGET_PREFIX)package: $(_r_require) $(call _r_list,package,$(call _r_select,$(RUST_DEFAULT_SLUGS),PUBLISH)) ## Package publishable crates.
##+ $(RUST_TARGET_PREFIX)publish.<slug>: Check publication. Set RUST_PUBLISH_DRY_RUN=false to publish.
##+ $(RUST_TARGET_PREFIX)package.<slug>: Prepare a source archive.
##+ $(RUST_TARGET_PREFIX)update.<slug>: Update the containing workspace lockfile.
##+ $(RUST_TARGET_PREFIX)fetch.<slug>: Populate the dependency cache.
##+ $(RUST_TARGET_PREFIX)vendor.<slug>: Vendor the containing workspace.
.PHONY: $(foreach v,update fetch vendor package publish,$(call _r_list,$v,$(RUST_CRATE_SLUGS)))
$(call _r_list,update,$(RUST_CRATE_SLUGS)): $(_r_p)update.%:
	@$(_r_plus)$(if $(filter $*,$(RUST_CRATE_SLUGS_NO_UPDATE)),$(call _r_skip,update,$*),$(call _r_workspace_cmd,$*,update,UPDATE))
$(call _r_list,fetch,$(RUST_CRATE_SLUGS)): $(_r_p)fetch.%:
	@$(_r_plus)$(call _r_workspace_cmd,$*,fetch,FETCH) $(foreach t,$(call _r_matrix,$*),$(call _r_target_flags,$(call _r_actual,$t),$*))
$(call _r_list,vendor,$(RUST_CRATE_SLUGS)): $(_r_p)vendor.%:
	@$(call _r_mkdir,$(RUST_VENDOR_DIR))
	@$(_r_plus)$(call _r_workspace_cmd,$*,vendor,VENDOR) $(call _r_q,$(call _r_absolute,$(RUST_VENDOR_DIR))/$(call _r_wkey,$*))
$(call _r_list,package,$(RUST_CRATE_SLUGS)): $(_r_p)package.%:
	@$(_r_plus)$(if $(filter $*,$(RUST_CRATE_SLUGS_NO_PUBLISH)),$(call _r_skip,package,$*),$(call _r_archive,$*,package,PACKAGE))
$(call _r_list,publish,$(RUST_CRATE_SLUGS)): $(_r_p)publish.%:
	@$(_r_plus)$(if $(filter $*,$(RUST_CRATE_SLUGS_NO_PUBLISH)),$(call _r_skip,publish,$*),$(call _r_archive,$*,publish,PUBLISH))
_r_meta_path = $(if $(RUST_METADATA_FILE),$(call _r_absolute,$(RUST_METADATA_FILE)),$(call _r_absolute,$(RUST_METADATA_DIR))/$(call _r_slug,$(call _r_rel,$1)).json)
$(RUST_TARGET_PREFIX)metadata: ## Write one metadata JSON file per workspace. Invoke separately.
	@$(if $(_r_roots),,$(error Set RUST_WORKSPACE_ROOTS in project.mk))$(if $(and $(RUST_METADATA_FILE),$(word 2,$(_r_roots))),$(error Use RUST_METADATA_DIR for multiple workspaces))$(call _r_mkdir,$(if $(RUST_METADATA_FILE),$(call _r_dec,$(dir $(call _r_enc,$(RUST_METADATA_FILE)))),$(RUST_METADATA_DIR)))
	@$(foreach d,$(_r_roots),$(call _r_metadata,$d) >$(call _r_q,$(call _r_meta_path,$d))$(_r_nl))


##@ [Rust] Foreign components, staging and queries

# Paths are public helper results, never shell fragments. Pass slug, kind,
# optional target, and optional target name. Use native for no --target.
_r_target_name = $(or $4,$(if $(filter bin,$2),$(call _r_bin,$1),$(call rust_library_name,$1)))
_r_host := $(or $(if $(or $(_r_dry),$(_r_independent)),,$(shell $(RUST_RUSTC_CMD) --print host-tuple 2>$(_r_null))),$(if $(filter true,$(IS_WINDOWS)),windows-msvc,$(if $(filter Darwin,$(shell uname -s 2>/dev/null)),apple,unix)))
_r_triple = $(if $(filter native host-tuple,$1),$(_r_host),$(patsubst %.json,%,$(notdir $1)))
_r_iswin = $(findstring windows,$1)
_r_abi = $(if $(filter bin,$1),$2$(if $(findstring wasm,$3),.wasm,$(if $(call _r_iswin,$3),.exe)),\
$(if $(filter lib rlib,$1),lib$2.rlib,\
$(if $(filter staticlib,$1),$(if $(findstring msvc,$3),$2.lib,lib$2.a),\
$(if $(filter import,$1),$(if $(findstring msvc,$3),$2.dll.lib,lib$2.dll.a),\
$(if $(filter dylib cdylib proc-macro,$1),$(if $(findstring wasm,$3),$2.wasm,$(if $(call _r_iswin,$3),$2.dll,lib$2.$(if $(findstring apple,$3),dylib,so))),$(error Unknown artifact kind '$1'))))))
_r_filename = $(strip $(call _r_abi,$2,$(call _r_target_name,$1,$2,$3,$4),$(call _r_triple,$(or $3,native))))
_r_profdir = $(if $(filter dev test,$1),debug,$(if $(filter bench release,$1),release,$1))
_r_profile_dir = $(call _r_td,$1)/$(if $(call _r_actual,$2),$(call _r_triple,$2)/)$(call _r_profdir,$(or $(call _r_profile,$1),dev))
rust_artifact_path = $(call _r_profile_dir,$1,$3)/$(call _r_filename,$1,$2,$3,$4)
_r_slice = $(if $(word 2,$(call _r_matrix,$1)),$(call _r_triple,$2)/)
_r_stem = $(or $(call _r_get,RUST_STAGE_NAME,$1),$(call _r_filename,$1,$2,$3,$4))
_r_basename = $(call _r_slice,$1,$3)$(call _r_stem,$1,$2,$3,$4)
_r_clash = $(word 2,$(filter $1,$(_r_outputs)))
rust_stage_path = $(RUST_STAGE_DIR)/$(if $(call _r_clash,$(call _r_basename,$1,$2,$3,$4)),$1/)$(call _r_basename,$1,$2,$3,$4)
rust_ldflags_path = $(RUST_OUT_DIR)/$(call _r_slice,$1,$2)$1.ldflags
_r_types = $(or $(subst $(_r_comma), ,$(call _r_type,$1)),$(filter $(_r_libs),$(call rust_target_kinds,$1)))
_r_default_types = $(or $(filter staticlib cdylib dylib proc-macro,$(call _r_types,$1)),$(filter lib rlib,$(call _r_types,$1)))
_r_kinds = $(strip $(or $(call _r_get,RUST_STAGE_KINDS,$1),$(if $(call _r_type,$1),$(call _r_types,$1),$(if $(call _r_bins,$1),bin) $(call _r_default_types,$1))))
_r_names_for = $(if $(filter bin,$2),$(or $(call _r_get,RUST_BIN,$1),$(call _r_bins,$1)),$(call rust_library_name,$1))
_r_files = $(foreach k,$(call _r_kinds,$1),$(foreach n,$(call _r_names_for,$1,$k),$k=$n))
_r_kind = $(firstword $(subst =, ,$1))
_r_name = $(lastword $(subst =, ,$1))
_r_items = $(call _r_files,$1) $(if $(and $(findstring msvc,$(call _r_triple,$2)),$(filter cdylib,$(call _r_kinds,$1)),$(if $(call _r_get,RUST_STAGE_NAME,$1),,1)),import=$(call rust_library_name,$1))
# One record per output, including the actual path Cargo reported.
_r_record = $(call _r_absolute,$(RUST_OUT_DIR))/records/$1/$(if $(filter native,$3),native,$(call _r_triple,$3))/$(or $(call _r_profile,$1),dev)/$2-$(call _r_target_name,$1,$2,$3,$4)
_r_source_dir = $(call _r_here,$(call rust_crate_slug_to_path,$1))
_r_scan = $(call rwildcard,$1/,*.rs,$(_r_prune) $(filter-out $1,$(foreach s,$(RUST_CRATE_SLUGS),$(call _r_source_dir,$s))))
_r_inputs = $(call _r_source_dir,$1)/Cargo.toml $(call _r_scan,$(call _r_source_dir,$1)) $(call _r_get,RUST_EXTRA_DEPS,$1) $(call _r_get,RUST_PRE_BUILD_DEPS,$1)
_r_wsdir = $(call _r_here,$(call _r_rel,$(call _r_field,$1,1)))
_r_sources = $(sort $(foreach s,$(call _r_peers,$1,$(RUST_CRATE_SLUGS)),$(_r_src.$s)) $(wildcard $(call _r_wsdir,$1)/Cargo.lock $(call _r_wsdir,$1)/Cargo.toml) $(filter-out %.d,$(MAKEFILE_LIST)))
$(foreach s,$(RUST_CRATE_SLUGS),$(eval _r_src.$s := $(call _r_inputs,$s)))
# Some Cargo versions write foo.d beside libfoo.a, others write libfoo.d.
_r_dep_candidates = $(call _r_profile_dir,$1,$3)/$(call _r_target_name,$1,$2,$3,$4).d $(basename $(call rust_artifact_path,$1,$2,$3,$4)).d
rust_depfile_path = $(firstword $(wildcard $(call _r_dep_candidates,$1,$2,$3,$4)) $(call _r_dep_candidates,$1,$2,$3,$4))
_r_dep_inputs = $(if $(wildcard $1),$(shell awk -v b=$(call _r_q,$(CARGO_BUILD_DEP_INFO_BASEDIR)) 'NR==1{for(i=2;i<=NF;i++)print (b!=""&&$$i!~/^(\/|[A-Za-z]:)/?b "/":"") $$i}' $(call _r_q,$1)))
_r_dep = $(if $(and $(call _r_true,RUST_USE_DEP_INFO,$1),$(if $(_r_cmd),,1)),$(wildcard $(call _r_dep_inputs,$(call rust_depfile_path,$1,$2,$3,$4))))

# Preserve mtime for identical bytes. Publish a complete new file atomically.
rust_copy_if_changed = $(if $(_r_cmd),$(call _r_win_copy,$1,$2),$(call _r_copy,$(call _r_q,$1),$(call _r_q,$2)))
_r_copy = if ! cmp -s $1 $2; then cp -f $1 $2.new && mv -f $2.new $2; fi
_r_win_copy = fc /b "$(call _r_win,$1)" "$(call _r_win,$2)" >NUL 2>NUL || copy /y /b "$(call _r_win,$1)" "$(call _r_win,$2)" >NUL
_r_copy_record = $(if $(_r_cmd),for /f "usebackq delims=" %%I in ("$(call _r_win,$1)") do ($(call _r_win_copy,%%~fI,$2)),src=$$(cat $(call _r_q,$1)) && $(call _r_copy,"$$src",$(call _r_q,$2)))
_r_stage_cmd = $(call _r_cd,$(call _r_ws,$1)) $(call _r_cargo,$1) $(if $(and $(call _r_type,$1),$(filter-out bin,$2)),rustc --lib --crate-type=$(call _r_q,$(call _r_type,$1)),build $(if $(filter bin,$2),--bin $(call _r_q,$4),--lib)) $(call rust_cargo_flags,$1,BUILD,$(call _r_actual,$3))
_r_message = $(if $(filter-out none,$(RUST_JSON)),--message-format=json-render-diagnostics)
_r_extract = $(if $(_r_message),$(call _r_json,artifact,$(call _r_dir,$1)/Cargo.toml,$4,$2,$(call _r_field,$1,4)) <"$5.json",$(call _r_print,$(call rust_artifact_path,$1,$2,$3,$4)))>"$5.path"
_r_order = $(call _r_pre,$1) $(call _r_deps,$1)
# Store the last command selection in a concrete key file. Changing profiles,
# features or target directories invalidates the previous key, also on A-B-A.
_r_key_id = $(if $(_r_cmd),$(or $(call _r_profile,$1),dev)-$(subst $(_r_comma),-,$(call _r_type,$1)),$(firstword $(shell printf '%s\n' $(call _r_q,$(call _r_stage_cmd,$1,lib,$2,) $(call _r_get,RUST_BIN,$1) $(call _r_kinds,$1)) | cksum)))
_r_key_dir = $(RUST_OUT_DIR)/records/$1/keys/$(call _r_slice,$1,$2)current
_r_key_path = $(call _r_key_dir,$1,$2)/$(call _r_key_id,$1,$2).key
define _r_key_rule
$(call _r_file,$3):
	@$$(call _r_mkdir,$(call _r_key_dir,$1,$2))
	@$(if $(_r_cmd),if exist "$(call _r_win,$(call _r_key_dir,$1,$2))\*.key" del /q "$(call _r_win,$(call _r_key_dir,$1,$2))\*.key",$(RM) "$(call _r_key_dir,$1,$2)"/*.key)
	@echo ready >"$$@"
endef

.PHONY: $(_r_p)stage $(_r_p)export $(_r_p)native-static-libs
$(RUST_TARGET_PREFIX)stage: $(_r_require) $(call _r_list,stage,$(RUST_DEFAULT_SLUGS)) ## Stage all selected artifacts and bindings.
$(RUST_TARGET_PREFIX)export: $(_r_p)stage ## Alias for stage.
$(RUST_TARGET_PREFIX)native-static-libs: $(_r_require) $(foreach s,$(RUST_DEFAULT_SLUGS),$(if $(filter staticlib,$(call _r_kinds,$s)),$(_r_p)native-static-libs.$s)) ## Capture native linker flags for staticlibs.
##+ $(RUST_TARGET_PREFIX)stage.<slug>: Build the selected crate and copy changed files.
##+ $(RUST_TARGET_PREFIX)export.<slug>: Alias for stage.<slug>.
##+ $(RUST_TARGET_PREFIX)native-static-libs.<slug>: Write ordered linker arguments.

# $1 slug, $2 kind, $3 triple, $4 name, $5 encoded destination, $6 record.
# A destination can be a direct prerequisite of another language's file rule.
define _r_stage_rule
_r_generated += $5
_r_products.$1 += $5
$(call _r_file,$5): $(call _r_sources,$1) $(call _r_dep,$1,$2,$3,$4) $(call _r_file,$7) | $(call _r_order,$1)
	@$$(_r_require_cargo)$$(call _r_std_check,$1,$3)$$(call _r_mkdir,$(call _r_dec,$(dir $5)))
	@$$(call _r_mkdir,$(call _r_dec,$(dir $(call _r_enc,$6))))
	@$$(_r_plus)$$(call _r_stage_cmd,$1,$2,$3,$4) $$(_r_message) >"$6.json"
	@$$(call _r_extract,$1,$2,$3,$4,$6)
	@$$(call _r_copy_record,$6.path,$$@)
endef
_r_stage_dest = $(call _r_enc,$(call rust_stage_path,$1,$2,$3,$4))
_r_claim = $(if $(filter $1,$(_r_generated)),$(error Duplicate Rust output $(call _r_dec,$1). Set RUST_STAGE_NAME.$2 or RUST_STAGE_KINDS.$2))
define _r_register
$(call _r_claim,$5,$1)
$(eval $(call _r_stage_rule,$1,$2,$3,$4,$5,$(call _r_record,$1,$2,$3,$4),$6))
$(if $(and $(filter bin staticlib cdylib import,$2),$(if $(and $(filter bin,$2),$(filter $1,$(RUST_CRATE_SLUGS_NO_BIN))),,1)),$(call _r_install_item,$1,$5,$(if $(filter bin,$2),bindir,libdir),$2))
endef

# A fresh private target directory forces the final rustc invocation even
# if Cargo cached a prior --print. Preserve ordering and repeated flags.
# A quoted sentinel lets the normal argv builder pass the shell-created path.
_r_isolated = __RUST_NATIVE_TEMP__
define _r_link_rule
_r_generated += $3
$(_r_p)native-static-libs.$1: $(call _r_file,$3)
$(call _r_file,$3): $(call _r_sources,$1) $(call _r_file,$4) | $(call _r_order,$1)
	@$$(_r_sh)$$(_r_require_cargo)$$(call _r_mkdir,$(call _r_dec,$(dir $3)))
	@$$(_r_plus)set -eu; d=$$$$(mktemp -d "$$(call _r_absolute,$$@).XXXXXXXX"); trap 'rm -rf "$$$$d"' 0; \
	$(call _r_cd,$(call _r_ws,$1)) $(call _r_cargo,$1) rustc --lib --crate-type=staticlib $(subst $(call _r_q,$(_r_isolated)),"$$$$d",$(call rust_cargo_flags,$1,BUILD,$(call _r_actual,$2),,$(_r_isolated))) --color never -- --print=native-static-libs -C metadata=make_$$$$$$$$ >"$$$$d/log" 2>&1 || { cat "$$$$d/log" >&2; exit 1; }; \
	awk '/^note: native-static-libs:/{sub(/^note: native-static-libs: */,"");print;ok=1} END{exit !ok}' "$$$$d/log" >"$$$$d/flags" || { cat "$$$$d/log" >&2; echo "Missing rustc native-static-libs note" >&2; exit 1; }; \
	$$(call _r_copy,"$$$$d/flags","$$(call _r_absolute,$$@)")
endef

# Generated bindings, C headers and .pc files use a separate command each.
define _r_hook_rule
_r_generated += $3
_r_hooks.$1 += $3
$(call _r_file,$3): $(foreach f,$(_r_products.$1),$(call _r_file,$f)) $(call _r_sources,$1)
	@$$(call _r_mkdir,$(call _r_dec,$(dir $3)))
	@$$(or $$(call _r_call,RUST_$2_CMD,$1),$$(error Set RUST_$2_CMD.$1 to write $$@.tmp))
	@$$(call rust_copy_if_changed,$$@.tmp,$$@)
	@$$(call _r_rm,$$@.tmp)
endef
define _r_hook
$(call _r_claim,$3,$1)
$(eval $(call _r_hook_rule,$1,$2,$3))
$(if $(filter FFI_HEADER PKG_CONFIG,$2),$(call _r_install_item,$1,$3,$(if $(filter FFI_HEADER,$2),includedir,pkgconfigdir),data))
endef


# Native installation operates on copies of the selected artifacts. For a
# matrix select one RUST_TARGET_TRIPLE per installation and a separate DESTDIR.
# Refuse to treat Cargo outputs themselves as installed copies.
_r_not_cache = $(if $(filter $(call _r_enc,$(call _r_td,$1))/%,$(abspath $2)),$(error Choose an installation prefix outside $(call _r_td,$1)))
_r_dest = $(call _r_enc,$(DESTDIR)$($1))/$(if $(call _r_clash,$(notdir $2)),$3/)$(notdir $2)
define _r_install_file
_r_installed.$1 += $3
$(if $(filter-out data import,$4),_r_strip.$1 += $3)
$(call _r_file,$3): $(call _r_file,$2) | $(_r_p)installdirs
	@$$(call _r_not_cache,$1,$3)$$(call _r_mkdir,$(call _r_dec,$(dir $3)))
	@$(if $(filter bin cdylib,$4),$$(INSTALL_PROGRAM),$$(INSTALL_DATA)) "$$<" "$$@"
endef
_r_install_item = $(if $(or $(filter $1,$(RUST_CRATE_SLUGS_NO_INSTALL)),$(word 2,$(call _r_matrix,$1)),$(and $(filter true,$(RUST_CARGO_C)),$(filter-out bin,$4))),,$(eval $(call _r_install_file,$1,$2,$(call _r_dest,$3,$2,$1),$4)))
_r_cmode = $(and $(filter true,$(RUST_CARGO_C)),$(filter-out $(RUST_CRATE_SLUGS_NO_LIB) $(RUST_CRATE_SLUGS_NO_INSTALL),$1))
_r_cfiles = $(if $(call _r_cmode,$1),$(foreach f,$(call _r_get,RUST_CINSTALL_FILES,$1),$(call _r_enc,$(DESTDIR))$f))
_r_files_installed = $(_r_installed.$1) $(call _r_cfiles,$1)
_r_check_install = $(foreach f,$(call _r_files_installed,$1),$(call _r_not_cache,$1,$f))$(if $(word 2,$(call _r_matrix,$1)),$(error Select one target per installation with RUST_TARGET_TRIPLE and clear RUST_TARGET_TRIPLES))$(if $(and $(call _r_cmode,$1),$(if $(call _r_cfiles,$1),,1)),$(error Set RUST_CINSTALL_FILES.$1 to cargo-c installed paths before DESTDIR for $@))
_r_skip_install = $(if $(strip $(call _r_files_installed,$1) $(call _r_cmode,$1)),,$(call _r_print,Skipping $1 - NO_INSTALL or no selected binary or C library))
_r_check_one = $(if $(_r_cmd),if not exist "$(call _r_win,$1)" exit /b 1,test -f $(call _r_q,$1) || { echo $(call _r_q,Missing $1) >&2; exit 1; })
##+ $(RUST_TARGET_PREFIX)install.<slug>: Install this package's selected outputs.
##+ $(RUST_TARGET_PREFIX)install-strip.<slug>: Install and strip this package.
##+ $(RUST_TARGET_PREFIX)uninstall.<slug>: Remove this package's installed outputs.
##+ $(RUST_TARGET_PREFIX)installcheck.<slug>: Verify this package's installation.
define _r_install_rules
.PHONY: $(addsuffix .$1,$(addprefix $(_r_p),install install-strip uninstall installcheck))
$(_r_p)install.$1: $(foreach f,$(_r_installed.$1),$(call _r_file,$f)) $(if $(call _r_cmode,$1),$(_r_p)cinstall.$1)
	@$$(if $$(word 2,$$(call _r_matrix,$1)),$$(error Install one target at a time))$$(call _r_skip_install,$1)
$(_r_p)install-strip.$1: $(_r_p)install.$1
	@$$(call _r_check_install,$1)$$(foreach f,$$(_r_strip.$1) $$(filter %.so %.dylib %.dll %.a,$$(call _r_cfiles,$1)),$$(STRIP) $$(if $$(filter %.a,$$f),-g) $$(call _r_q,$$(call _r_dec,$$f))$$(_r_nl))
$(_r_p)uninstall.$1:
	@$$(call _r_check_install,$1)$$(call _r_skip_install,$1)$$(foreach f,$$(call _r_files_installed,$1),$$(call _r_rm,$$(call _r_dec,$$f))$$(_r_nl))
$(_r_p)installcheck.$1:
	@$$(call _r_check_install,$1)$$(call _r_skip_install,$1)$$(foreach f,$$(call _r_files_installed,$1),$$(call _r_check_one,$$(call _r_dec,$$f))$$(_r_nl))
	@$$(call _r_call,RUST_INSTALLCHECK_CMD,$1)
endef
# Duplicate ABI basenames across independent workspaces need separate
# directories. Preserve the filename for the platform linker.
_r_outputs := $(foreach s,$(RUST_CRATE_SLUGS),$(foreach t,$(call _r_matrix,$s),$(foreach f,$(call _r_items,$s,$t),$(call _r_basename,$s,$(call _r_kind,$f),$t,$(call _r_name,$f)))))
_r_generated :=
define _r_slice_rules
$(eval $(call _r_key_rule,$1,$2,$3))
$(foreach f,$(call _r_items,$1,$2),$(call _r_register,$1,$(call _r_kind,$f),$2,$(call _r_name,$f),$(call _r_stage_dest,$1,$(call _r_kind,$f),$2,$(call _r_name,$f)),$3))
$(if $(filter-out $(RUST_CRATE_SLUGS_NO_LIB),$1),$(eval $(call _r_link_rule,$1,$2,$(call _r_enc,$(call rust_ldflags_path,$1,$2)),$3)))
endef
define _r_package_rules
.PHONY: $(_r_p)stage.$1 $(_r_p)export.$1 $(_r_p)native-static-libs.$1
$(_r_p)export.$1: $(_r_p)stage.$1
$(_r_p)stage.$1: $(foreach f,$(_r_products.$1) $(_r_hooks.$1),$(call _r_file,$f))
	@$$(if $$(_r_products.$1),$$(call _r_call,RUST_POST_STAGE_CMD,$1),$$(error No stage outputs for $1. Set RUST_STAGE_KINDS.$1))
$(if $(filter $1,$(RUST_CRATE_SLUGS_NO_LIB)),$(_r_p)native-static-libs.$1: ; @$$(error $1 has no library))
endef
define _r_produce
$(foreach t,$(call _r_matrix,$1),$(call _r_slice_rules,$1,$t,$(call _r_enc,$(call _r_key_path,$1,$t))))
$(foreach h,BINDINGS FFI_HEADER PKG_CONFIG,$(if $(call _r_get,RUST_$h,$1),$(call _r_hook,$1,$h,$(call _r_enc,$(call _r_get,RUST_$h,$1)))))
$(eval $(call _r_package_rules,$1))
$(eval $(call _r_install_rules,$1))
endef
$(strip $(foreach s,$(RUST_CRATE_SLUGS),$(call _r_produce,$s)))

# Query targets emit exactly one value, with no Cargo log on stdout.
_r_query = $(call _r_valid,$(RUST_CRATE))
_r_qkind = $(or $(RUST_ARTIFACT_KIND),$(firstword $(call _r_kinds,$(_r_query))))
_r_qtarget = $(firstword $(call _r_matrix,$(_r_query)))
_r_qrecord = $(call _r_record,$(_r_query),$(_r_qkind),$(_r_qtarget),).path
_r_exact = $(strip $(if $(and $(wildcard $(call _r_file,$(call _r_enc,$(call _r_key_path,$(_r_query),$(_r_qtarget))))),$(wildcard $(call _r_file,$(call _r_enc,$(_r_qrecord))))),$(shell $(call _r_cat,$(_r_qrecord)))))
.PHONY: $(addprefix $(_r_p),print-crates print-package-name print-target-dir print-artifact-path print-native-static-libs)
$(RUST_TARGET_PREFIX)print-crates: ## Print all known crate slugs.
	@$(call _r_print,$(RUST_CRATE_SLUGS))
$(RUST_TARGET_PREFIX)print-package-name: ## Print the Cargo package name.
	@$(call _r_print,$(call _r_field,$(_r_query),4))
$(RUST_TARGET_PREFIX)print-target-dir: ## Print the effective target directory.
	@$(call _r_print,$(call _r_td,$(_r_query)))
$(RUST_TARGET_PREFIX)print-artifact-path: ## Print the last reported or estimated artifact path.
	@$(call _r_print,$(or $(if $(wildcard $(call _r_file,$(call _r_enc,$(_r_exact)))),$(_r_exact)),$(call rust_artifact_path,$(_r_query),$(_r_qkind),$(_r_qtarget),)))
$(RUST_TARGET_PREFIX)print-native-static-libs: $(_r_p)native-static-libs.$(RUST_CRATE) ## Print the selected slice's native linker flags.
	@$(call _r_cat,$(call rust_ldflags_path,$(_r_query),$(_r_qtarget)))

# cargo-c uses its own native ABI metadata, including the library SONAME.
_r_cdirs = $(foreach v,prefix bindir libdir includedir pkgconfigdir,--$v $(call _r_q,$($v))) $(if $(DESTDIR),--destdir $(call _r_q,$(DESTDIR)))
_r_c = $(call _r_need,cargo-$2,cargo install cargo-c)$(call _r_op,$1,$2,$(if $(filter ctest,$2),TEST,BUILD),$3) $(_r_cdirs)
##+ $(RUST_TARGET_PREFIX)cbuild: Build C libraries with cargo-c. Accepts .<slug>.
$(eval $(call _r_rules,cbuild,CBUILD,LIB,,pre))
##+ $(RUST_TARGET_PREFIX)cinstall: Install C libraries with cargo-c. Accepts .<slug>.
$(eval $(call _r_rules,cinstall,CINSTALL,LIB,,pre))
##+ $(RUST_TARGET_PREFIX)ctest: Test C libraries with cargo-c. Accepts .<slug>.
$(eval $(call _r_rules,ctest,CTEST,LIB,,pre))

# Give direct misspellings a useful diagnostic without adding broad implicit
# rules that could interfere with pattern rules in other included files.
_r_verbs := all build check cargo-check test fmt format lint lint-format clippy doc api doc-json doc-text doc-all doc-search public-api bench bin-run example example-run update fetch vendor package publish generate fix cover stage export native-static-libs install uninstall install-strip installcheck cbuild cinstall ctest miri mutants expand hack udeps msrv semver-checks audit deny lock-check
_r_catalog := $(_r_verbs) api-all run run-example html dist installdirs clean mostlyclean distclean maintainer-clean metadata lock-update print-crates print-target-dir print-package-name print-artifact-path print-native-static-libs toolchain-show toolchain-install toolchain-install-doc toolchain-update tools debug-vars rustc rustc-test
_r_suffix = $(patsubst $1.%,%,$(filter $1.%,$(_r_goals)))
_r_known := $(RUST_CRATE_SLUGS) $(foreach f,$(RUST_PROFILES),$(addsuffix .$f,$(RUST_CRATE_SLUGS)))
$(foreach v,$(_r_verbs),$(foreach s,$(filter-out $(_r_known),$(call _r_suffix,$v)),$(if $(call _r_valid,$s),)))


# llvm-cov cleans raw data before each run. Isolate concurrent packages.
_r_cov = $(call _r_enc,$(RUST_COVERAGE_DIR)/crates/$1.lcov)
_r_cov_tools = $(call _r_need,cargo-llvm-cov,cargo install cargo-llvm-cov --locked)$(if $(or $(_r_dry),$(and $(LLVM_COV),$(LLVM_PROFDATA)),$(wildcard $(call _r_file,$(call _r_enc,$(shell $(call _r_cd,$(call _r_ws,$1)) $(call _r_q,$(RUSTC)) $(call _r_tc,$1) --print sysroot 2>$(_r_null))))/lib/rustlib/*/bin/llvm-cov$(_r_exe))),,$(error Run rustup $(call _r_tc,$1) component add llvm-tools-preview))
##+ $(RUST_TARGET_PREFIX)cover.<slug>: Collect LCOV records for one crate.
define _r_cov_rule
.PHONY: $(_r_p)cover.$1
$(_r_p)cover.$1: $(call _r_file,$2)
$(call _r_file,$2): $(call _r_sources,$1) | $(call _r_order,$1)
	@$$(_r_require_cargo)$$(call _r_cov_tools,$1)$$(call _r_mkdir,$(call _r_dec,$(dir $2)))
	@$$(_r_plus)$(call _r_cd,$(call _r_ws,$1)) $$(call _r_local_env,CARGO_LLVM_COV_TARGET_DIR,$$(call _r_absolute,$$@).cache) $$(call _r_call,RUST_COVER,$1,$$(call _r_target,$1)) --lcov --output-path "$$(call _r_absolute,$$@).tmp"
	@$$(call rust_copy_if_changed,$$@.tmp,$$@)
	@$$(call _r_rm,$$@.tmp)
endef
$(foreach s,$(RUST_CRATE_SLUGS),$(eval $(call _r_cov_rule,$s,$(call _r_cov,$s))))
_r_covered := $(call _r_select,$(RUST_DEFAULT_SLUGS),TESTS)
$(eval $(_r_v)COVER_TARGETS := $(call _r_list,cover,$(_r_covered)))
_r_merged := $(call _r_enc,$(RUST_COVERAGE_ALL_CRATES_FILE))
.PHONY: $(_r_p)cover
$(RUST_TARGET_PREFIX)cover: $(_r_require) $(call _r_file,$(_r_merged)) ## Combine the default crates' complete LCOV records.
# LLVM can omit the final newline. Separate records explicitly.
$(call _r_file,$(_r_merged)): $(foreach s,$(_r_covered),$(call _r_file,$(call _r_cov,$s)))
	@$(if $(_r_covered),,$(error No testable crates for coverage))$(call _r_mkdir,$(call _r_dec,$(dir $(_r_merged))))
	@$(call _r_rm,$@.tmp)
	@$(foreach s,$(_r_covered),$(call _r_cat,$(call _r_dec,$(call _r_cov,$s))) >>"$@.tmp" && $(if $(_r_cmd),echo.,printf '\n') >>"$@.tmp"$(_r_nl))
	@$(call rust_copy_if_changed,$@.tmp,$@)
	@$(call _r_rm,$@.tmp)

##@ Bare rustc

_r_be = $(sort $(filter-out dep-info,$(subst $(_r_comma), ,$(call _r_get,RUST_RUSTC_EMIT,$1))))
_r_bd = $(call _r_norm,$(RUST_OUT_DIR))/rustc/$1
_r_bs = $(or $(call _r_enc,$(RUST_RUSTC_SOURCE.$1)),$(filter $1.rs %/$1.rs,$(call _r_norm,$(RUST_SINGLE_FILE_SOURCES))),$1.rs)
_r_bsrc = $(if $(or $(filter /%,$(call _r_bs,$1)),$(findstring :/,$(call _r_bs,$1))),,$(_r_base)/)$(call _r_bs,$1)
_r_bx.obj := .o
_r_bx.llvm-bc := .bc
_r_bx.metadata := .rmeta
_r_bx.dep-info := .d
_r_bx.test := .test$(_r_exe)
_r_blib = $(filter lib rlib,$(call _r_get,RUST_RUSTC_CRATE_TYPE,$1))
_r_blink = $(or $(call _r_get,RUST_RUSTC_LINK_SUFFIX,$1),$(if $(call _r_blib,$1),.rlib,$(or $(_r_exe),.bin)))
_r_bfile = $(call _r_file,$(call _r_enc,$(call rust_unit_output,$1,$2,$3)))
rust_unit_output = $(call _r_bd,$1)/$(if $(filter test,$2),test/)$(if $(and $(filter link,$2),$(call _r_blib,$1)),lib)$(or $3,$1)$(if $(filter link,$2),$(call _r_blink,$1),$(or $(_r_bx.$2),.$2))
_r_bcompile = $(RUST_RUSTC_CMD) $(call _r_tc,$1) --edition=$(call _r_get,RUST_SINGLE_FILE_EDITION,$1) --crate-name $(subst -,_,$1) $(if $(call _r_target,$1),--target $(call _r_q,$(call _r_target,$1))) $(call _r_args,$(call _r_get,RUST_RUSTC_FLAGS,$1)) $(call _r_q,$(call _r_dec,$(call _r_bsrc,$1)))

.PHONY: $(_r_p)rustc $(_r_p)rustc-test
$(RUST_TARGET_PREFIX)rustc: $(addprefix $(_r_p)rustc.,$(RUST_RUSTC_UNITS)) ## Compile listed units without Cargo.
$(RUST_TARGET_PREFIX)rustc-test: $(addprefix $(_r_p)rustc-test.,$(RUST_RUSTC_UNITS)) ## Build and run single-file tests.
$(_r_p)rustc $(_r_p)rustc-test:
	@$(if $(RUST_RUSTC_UNITS),,$(error Set RUST_SINGLE_FILE_SOURCES or RUST_RUSTC_UNITS))

##+ $(RUST_TARGET_PREFIX)rustc.<unit>: Emit all requested outputs for one unit.
##+ $(RUST_TARGET_PREFIX)rustc-test.<unit>: Run one unit's tests.
# Multi-target pattern rules share a single compiler invocation even on 3.81.
# Separate --out-dir paths isolate concurrent rustc and rustc --test temporaries.
# rustc leaves spaces unescaped in output names in .d files. In such trees,
# list transitive dependencies in RUST_RUSTC_DEPS.<unit>.
define _r_brule
.PHONY: $(_r_p)rustc.$1 $(_r_p)rustc-test.$1
$(_r_p)rustc.$1: $(foreach e,$(call _r_be,$1),$(call _r_bfile,$1,$e))
$(foreach e,$(call _r_be,$1),$(call _r_bfile,$1,$e,%)): $(call _r_file,$(call _r_bsrc,$1)) $(call _r_get,RUST_RUSTC_DEPS,$1)
	@$$(call _r_mkdir,$(call _r_bd,$1))
	@$$(_r_plus)$$(call _r_bcompile,$1) --out-dir "$(call _r_bd,$1)" --crate-type=$(call _r_get,RUST_RUSTC_CRATE_TYPE,$1) $(foreach e,dep-info $(call _r_be,$1),--emit=$(call _r_q,$e=$(call rust_unit_output,$1,$e)))
$(call _r_bfile,$1,test): $(call _r_file,$(call _r_bsrc,$1)) $(call _r_get,RUST_RUSTC_DEPS,$1)
	@$$(call _r_mkdir,$(call _r_bd,$1)/test)
	@$$(_r_plus)$$(call _r_bcompile,$1) --out-dir "$(call _r_bd,$1)/test" --test --emit=dep-info="$$@.d" --emit=link="$$@"
$(_r_p)rustc-test.$1: $(call _r_bfile,$1,test)
	@$$(call _r_get,RUST_RUSTC_TEST_RUNNER,$1) "$$<" $$(call _r_args,$$(ARGS))
# Prevent the built-in %: %.o from trying to relink included .d files.
$(call _r_bfile,$1,dep-info) $(call _r_bfile,$1,test).d: ;
$(if $(findstring $(_r_space),$(call _r_bd,$1)),,-include $(wildcard $(call rust_unit_output,$1,dep-info) $(call rust_unit_output,$1,test).d))
endef
$(foreach u,$(sort $(RUST_RUSTC_UNITS)),$(if $(and $(filter 1,$(words $(call _r_bs,$u))),$(call _r_be,$u)),$(eval $(call _r_brule,$u)),$(error Check RUST_RUSTC_SOURCE.$u and RUST_RUSTC_EMIT.$u)))

##@ [Rust] Toolchain

_r_up = $(call _r_q,$(RUSTUP))
_r_project_up = $(call _r_need,$(RUSTUP),install rustup)$(call _r_cd,$(PROJECT_ROOT)) $(_r_up) $(if $(RUST_TOOLCHAIN),+$(RUST_TOOLCHAIN))
_r_doc_up = $(call _r_need,$(RUSTUP),install rustup)$(call _r_cd,$(PROJECT_ROOT)) $(_r_up) $(if $(RUST_DOC_TOOLCHAIN),+$(RUST_DOC_TOOLCHAIN))
.PHONY: $(_r_p)toolchain-show $(_r_p)toolchain-install $(_r_p)toolchain-install-doc $(_r_p)toolchain-update
$(RUST_TARGET_PREFIX)toolchain-show: ## Show the selected compiler and installed components.
	@$(if $(call _r_which,$(RUSTUP)),$(_r_project_up) show,echo rustup absent)
	@$(if $(call _r_which,$(RUSTUP)),$(_r_project_up) component list --installed)
	@$(if $(call _r_which,$(RUSTC)),$(call _r_cd,$(PROJECT_ROOT)) $(call _r_q,$(RUSTC)) $(if $(RUST_TOOLCHAIN),+$(RUST_TOOLCHAIN)) --version,echo rustc absent)
	@$(if $(call _r_which,$(CARGO)),$(call _r_cd,$(PROJECT_ROOT)) $(RUST_CARGO_CMD) $(if $(RUST_TOOLCHAIN),+$(RUST_TOOLCHAIN)) --version,echo cargo absent)

# Use the active-toolchain form. Installing by positional name can set a
# global default when none exists. Update only after confirming installation.
$(RUST_TARGET_PREFIX)toolchain-install: ## Install the selected project toolchain with recent rustup.
	@$(_r_project_up) toolchain install --profile minimal --no-self-update --no-update
	@$(if $(RUST_COMPONENTS),$(_r_project_up) component add $(call _r_args,$(RUST_COMPONENTS)))

$(RUST_TARGET_PREFIX)toolchain-install-doc: ## Install the nightly doc toolchain and rust-docs-json via rustup.
	@$(_r_doc_up) toolchain install --profile minimal --no-self-update --no-update
	@$(if $(RUST_DOC_COMPONENTS),$(_r_doc_up) component add $(call _r_args,$(RUST_DOC_COMPONENTS)))

_r_active = $(if $(_r_dry),$(or $(RUST_TOOLCHAIN),ACTIVE),$(firstword $(shell $(_r_project_up) show active-toolchain)))
$(RUST_TARGET_PREFIX)toolchain-update: $(_r_p)toolchain-install ## Update only the active toolchain.
	@$(_r_up) update --no-self-update $(call _r_q,$(or $(_r_active),$(error rustup show active-toolchain failed)))

##@ [Rust] Optional Tools

# Run diagnostics from the selected crate. Audit and deny use the workspace.
_r_opt = $(call _r_need,cargo-$2,cargo install cargo-$2)$(call _r_cd,$(call _r_dir,$1)) $(call _r_cargo,$1) $2
_r_nightly_check = $(if $(_r_dry),,$(if $(findstring nightly,$(shell $(call _r_cd,$(call _r_dir,$1)) $(call _r_q,$(RUSTC)) $(call _r_tc,$1) --version 2>$(_r_null))),,$(error $2 requires nightly. Set RUST_TOOLCHAIN.$1=nightly and run rustup +nightly toolchain install$(if $(filter Miri,$2), then rustup +nightly component add miri rust-src))))
_r_local_env = $(if $(_r_cmd),set "$1=$2" &&,$1=$(call _r_q,$2))
_r_miri = $(call _r_cd,$(call _r_dir,$1)) $(if $(call _r_get,RUST_MIRI_SYSROOT,$1),$(call _r_local_env,MIRI_SYSROOT,$(call _r_get,RUST_MIRI_SYSROOT,$1))) $(call _r_cargo,$1) miri
_r_miri_hint = rustup $(or $(call _r_tc,$1),+nightly) component add miri rust-src
_r_offline_tool = $(filter true,$(RUST_OFFLINE) $(RUST_FROZEN) $(CARGO_NET_OFFLINE))
_r_installed_msrv = $(firstword $(filter $2 $2-% $2.0 $2.0-%,$(shell $(_r_up) toolchain list 2>$(_r_null))))
_r_msrv = $(if $2,$(RUST_CARGO_CMD) +$2 check $(call rust_cargo_flags,$1,BUILD),echo $(call _r_q,Skipping $1 - MSRV unspecified or toolchain unavailable))

define _r_optional_rules
.PHONY: $(_r_p)$1 $(addprefix $(_r_p)$1.,$(RUST_CRATE_SLUGS))
$(_r_p)$1: $(_r_require) $(addprefix $(_r_p)$1.,$2)
ifneq ($(strip $(RUST_CRATE_SLUGS)),)
$(addprefix $(_r_p)$1.,$(RUST_CRATE_SLUGS)): $(_r_p)$1.%:
	@$$(_r_plus)$$(_r_opt_$1)
endif
endef
##+ $(RUST_TARGET_PREFIX)miri: Test under the nightly interpreter. Accepts .<slug>.
$(eval $(call _r_optional_rules,miri,$(filter-out $(RUST_CRATE_SLUGS_NO_MIRI),$(RUST_DEFAULT_SLUGS))))
define _r_opt_miri
$(call _r_nightly_check,$*,Miri)$(if $(or $(_r_dry),$(shell $(call _r_cd,$(call _r_dir,$*)) $(_r_up) $(call _r_tc,$*) which cargo-miri 2>$(_r_null))),,$(error $(call _r_miri_hint,$*)))$(call _r_miri,$*) setup $(if $(call _r_target,$*),--target $(call _r_q,$(call _r_target,$*)))
	@$(_r_plus)$(call _r_miri,$*) test $(call rust_cargo_flags,$*,TEST)
endef

##+ $(RUST_TARGET_PREFIX)mutants: Check that the tests catch changes to the code. Accepts .<slug>.
$(eval $(call _r_optional_rules,mutants,$(RUST_DEFAULT_SLUGS)))
# It tests a changed copy, so no path to the original may reach cargo test.
_r_opt_mutants = $(call _r_opt,$*,mutants) -p $(call _r_field,$*,4) --output $(call _r_q,$(call _r_absolute,$(RUST_OUT_DIR))/mutants/$*) $(call _r_args,$(call _r_get,RUST_MUTANTS_FLAGS,$*) $(OPTIONS)) -- $(call _r_policy,$*) $(call _r_features,$*,TEST)

##+ $(RUST_TARGET_PREFIX)expand: Display expanded macros. Accepts .<slug>.
$(eval $(call _r_optional_rules,expand,$(RUST_DEFAULT_SLUGS)))
_r_opt_expand = $(call _r_opt,$*,expand) $(call rust_cargo_flags,$*,BUILD)

##+ $(RUST_TARGET_PREFIX)hack: Check the feature powerset. Accepts .<slug>.
$(eval $(call _r_optional_rules,hack,$(RUST_DEFAULT_SLUGS)))
_r_opt_hack = $(call _r_opt,$*,hack) check --feature-powerset $(call rust_cargo_flags,$*,BUILD)

##+ $(RUST_TARGET_PREFIX)udeps: Check for unused dependencies on nightly. Accepts .<slug>.
$(eval $(call _r_optional_rules,udeps,$(RUST_DEFAULT_SLUGS)))
_r_opt_udeps = $(call _r_need,cargo-udeps,cargo install cargo-udeps)$(call _r_nightly_check,$*,udeps)$(call _r_cd,$(call _r_dir,$*)) $(call _r_cargo,$*) udeps $(call rust_cargo_flags,$*,BUILD)

##+ $(RUST_TARGET_PREFIX)semver-checks: Check public API compatibility. Accepts .<slug>.
$(eval $(call _r_optional_rules,semver-checks,$(filter-out $(RUST_CRATE_SLUGS_NO_LIB),$(RUST_DEFAULT_SLUGS))))
_r_opt_semver-checks = $(call _r_need,cargo-semver-checks,cargo install cargo-semver-checks)$(call _r_cd,$(call _r_dir,$*)) $(call _r_local_env,CARGO_TARGET_DIR,$(call _r_td,$*)) $(call _r_cargo,$*) semver-checks -p $(call _r_field,$*,4) $(call _r_args,$(call _r_get,RUST_SEMVER_FLAGS,$*) $(OPTIONS))

##+ $(RUST_TARGET_PREFIX)msrv: Check the declared minimum Rust version if installed. Accepts .<slug>.
$(eval $(call _r_optional_rules,msrv,$(RUST_DEFAULT_SLUGS)))
_r_opt_msrv = $(call _r_cd,$(call _r_dir,$*)) $(call _r_msrv,$*,$(if $(filter-out -,$(call _r_field,$*,7)),$(call _r_installed_msrv,$*,$(call _r_field,$*,7))))

##+ $(RUST_TARGET_PREFIX)audit: Audit workspace lockfiles against RustSec. Accepts .<slug>.
$(eval $(call _r_optional_rules,audit,$(_r_leaders)))
_r_opt_audit = $(call _r_need,cargo-audit,cargo install cargo-audit)$(call _r_cd,$(call _r_ws,$*)) $(call _r_cargo,$*) audit --file Cargo.lock $(if $(_r_offline_tool),--no-fetch) $(call _r_args,$(call _r_get,RUST_AUDIT_FLAGS,$*) $(OPTIONS))

##+ $(RUST_TARGET_PREFIX)deny: Check workspace dependency policy. Accepts .<slug>.
$(eval $(call _r_optional_rules,deny,$(_r_leaders)))
_r_opt_deny = $(call _r_need,cargo-deny,cargo install cargo-deny)$(call _r_cd,$(call _r_ws,$*)) $(call _r_cargo,$*) deny $(if $(_r_offline_tool),--offline) $(if $(filter true,$(RUST_FROZEN) $(RUST_LOCKED)),--locked) check $(call _r_args,$(call _r_get,RUST_DENY_FLAGS,$*) $(OPTIONS))

##@ [Rust] Textual Docs & Public API

# Nightly rustdoc JSON, ferritin (go doc [-all]), and cargo-public-api use
# isolated target caches under RUST_OUT_DIR/doc-cache (split per tool so
# concurrent runs cannot overwrite doc/<lib>.json or mix private-item flags)
# while keeping stable target/ and user-configured RUST_DOC_JSON_DIR clean.
_r_doc_tc = $(addprefix +,$(call _r_get,RUST_DOC_TOOLCHAIN,$1))
_r_doc_cargo = $(call _r_get,RUST_CARGO_CMD,$1) $(call _r_doc_tc,$1) $(_r_config)
_r_doc_cache = $(call _r_absolute,$(RUST_OUT_DIR))/doc-cache/$(if $2,$2/,)$(call _r_wkey,$1)
_r_doc_nightly_hint = $(or $(filter nightly%,$(call _r_get,RUST_DOC_TOOLCHAIN,$1)),nightly)
_r_doc_nightly_check = $(if $(_r_dry),,$(if $(findstring nightly,$(shell $(call _r_cd,$(if $1,$(call _r_ws,$1),$(PROJECT_ROOT))) $(call _r_local_env,RUSTUP_AUTO_INSTALL,0) $(call _r_q,$(RUSTC)) $(call _r_doc_tc,$1) --version 2>$(_r_null))),,$(error $2 requires nightly (RUST_DOC_TOOLCHAIN='$(call _r_get,RUST_DOC_TOOLCHAIN,$1)'). Run $(notdir $(MAKE)) $(_r_p)toolchain-install-doc$(if $(filter nightly%,$(call _r_get,RUST_DOC_TOOLCHAIN,$1)),, RUST_DOC_TOOLCHAIN=nightly) or rustup +$(call _r_doc_nightly_hint,$1) toolchain install --profile minimal)))
_r_doc_ferritin_check = $(call _r_doc_ferritin_tc_warn,$1)$(if $(_r_dry),,$(if $(findstring nightly,$(shell $(call _r_cd,$(call _r_ws,$1)) $(call _r_local_env,RUSTUP_AUTO_INSTALL,0) rustup run nightly rustc --version 2>$(_r_null))),,$(error $2 requires nightly. Run rustup toolchain install nightly --profile minimal)))
_r_doc_ferritin_tc_warn = $(if $(or $(_r_dry),$(filter nightly,$(call _r_get,RUST_DOC_TOOLCHAIN,$1))),,$(warning Note: ferritin invokes 'rustup run nightly' directly and ignores RUST_DOC_TOOLCHAIN='$(call _r_get,RUST_DOC_TOOLCHAIN,$1)'))
_r_doc_libs := $(filter-out $(RUST_CRATE_SLUGS_NO_LIB) $(RUST_CRATE_SLUGS_NO_DOC),$(RUST_DEFAULT_SLUGS))
_r_lib_slug_map := $(foreach s,$(filter-out $(RUST_CRATE_SLUGS_NO_LIB),$(RUST_CRATE_SLUGS)),$(subst -,_,$(call rust_library_name,$s))$(MAP_SEPARATOR)$s)
_r_doc_strip_root = $(patsubst ::%,%,$(strip $1))
_r_doc_head = $(firstword $(subst ::, ,$(call _r_doc_strip_root,$1)))
_r_doc_item_slug = $(firstword $(call map_value_by_key,$(_r_lib_slug_map),$(subst -,_,$(call _r_doc_head,$1))))
_r_doc_path = $(if $(strip $2),$(if $(filter $1,$(subst -,_,$(call _r_doc_head,$2))),$(if $(filter $(call _r_doc_head,$2),$(call _r_doc_strip_root,$2)),$1,$1::$(patsubst $(call _r_doc_head,$2)::%,%,$(call _r_doc_strip_root,$2))),$1::$(call _r_doc_strip_root,$2)),$1)

rust_doc_json_path = $(RUST_DOC_JSON_DIR)/$1.json
_r_doc_json_emitted = $(call _r_doc_cache,$1,json)/$(if $(call _r_target,$1),$(call _r_triple,$(call _r_target,$1))/)doc/$(call rust_library_name,$1).json
_r_doc_json = $(call _r_doc_cargo,$1) rustdoc $(call rust_cargo_flags,$1,DOC_JSON,$2,,$(or $3,$(call _r_doc_cache,$1,json))) --lib -- -Z unstable-options --output-format json $(if $(call _r_true,RUST_DOC_PRIVATE,$1),--document-private-items) $(call _r_args,$(call _r_get,RUST_DOC_RUSTDOC_FLAGS,$1))

# Multi-platform pinned tool resolution (no global PATH, ~/.cargo/bin, or home-dir cache mutation).
# Built tool binaries live under RUST_TOOLS_DIR (default $(RUST_OUT_DIR)/tools, removed by distclean),
# reusing Cargo's standard CARGO_HOME/registry cache. Works on POSIX, MSYS2/Git Bash, and cmd.exe.
_r_tool_dir = $(call _r_absolute,$(RUST_TOOLS_DIR))/$1-$2
_r_tool_bin = $(call _r_tool_dir,$1,$2)/bin/$3$(_r_exe)
_r_tool_tdir = $(call _r_absolute,$(RUST_TOOLS_DIR))/.target
_r_tool_cargo = $(call _r_q,$(call _r_norm,$(CARGO))) $(addprefix +,$(RUST_TOOL_TOOLCHAIN))
_r_cargo_home = $(or $(call _r_norm,$(CARGO_HOME)),$(if $(_r_cmd),$(USERPROFILE),$(HOME))/.cargo)
_r_cargo_home_bin = $(if $(or $(filter /%,$(_r_cargo_home)),$(findstring :/,$(_r_cargo_home))),,$(call _r_ws,$1)/)$(_r_cargo_home)/bin
_r_tool_path = $(if $(_r_cmd),set "PATH=$(if $1,$(call _r_win,$1);)%PATH%;$(call _r_win,$2);$(call _r_win,$(call _r_absolute,$2))" &&,PATH=$(if $1,$(call _r_q,$1):)"$$PATH":$(call _r_q,$2):$(call _r_q,$(call _r_absolute,$2)))
_r_tool_exists = $(wildcard $(call _r_file,$(call _r_enc,$1)))
_r_tool_pinned = $(and $(strip $2),$(filter $3,$4),$(if $(word 2,$4),,1))
_r_tool_ver_ok = $(if $(_r_dry),,$(and $(call _r_which,$1),$(filter $2,$(word 2,$(shell $(call _r_q,$1) --version 2>$(_r_null))))))
# Cargo without --force refuses to replace existing binaries. Never delete a
# configured tool directory, even after a failed or concurrent installation.
_r_tool_install = $(_r_tool_cargo) install --locked --no-track --root $(call _r_q,$(call _r_tool_dir,$1,$2)) --target-dir $(call _r_q,$(_r_tool_tdir)) --version $(call _r_q,=$2) $(if $(_r_offline_tool),--offline) $(call _r_q,$1)
_r_tool_cached = $(call _r_tool_exists,$(call _r_tool_bin,$1,$2,$3))
_r_tool_verify = $(if $(call _r_tool_ver_ok,$(call _r_tool_bin,$1,$2,$3),$2),1,$(error Expected executable $3 version $2 at $(call _r_tool_bin,$1,$2,$3)))
_r_tool_use_cached = $(and $(call _r_tool_pinned,$1,$2,$3,$4),$(if $(_r_dry),1,$(if $(or $(call _r_tool_cached,$1,$2,$3),$(if $(call _r_tool_ver_ok,$3,$2),,1)),$(call _r_tool_verify,$1,$2,$3))))
_r_tool_ensure = $(if $(_r_dry),,$(if $(call _r_tool_pinned,$1,$2,$3,$4),$(if $(or $(call _r_tool_cached,$1,$2,$3),$(call _r_tool_ver_ok,$3,$2)),,$(call _r_tool_install,$1,$2,$3)),$(call _r_need,$4,set $5=<ver> or install $1)))

_r_ferritin_default = $(and $(_r_default_ferritin),$(filter undefined,$(origin RUST_FERRITIN_CMD.$1)))
_r_ferritin_dep = $(if $(call _r_ferritin_default,$1),$(_r_p)_tool-ferritin)
_r_ferritin_cmd_eff = $(if $(and $(call _r_ferritin_default,$1),$(call _r_tool_use_cached,ferritin,$(RUST_FERRITIN_VERSION),ferritin,$(FERRITIN))),$(call _r_q,$(call _r_tool_bin,ferritin,$(RUST_FERRITIN_VERSION),ferritin)),$(or $(call _r_get,RUST_FERRITIN_CMD,$1),$(error Missing RUST_FERRITIN_CMD$(if $1, for $1))))
_r_ferritin_env = $(if $(call _r_get,RUST_FERRITIN_HOME,$1),$(call _r_local_env,FERRITIN_HOME,$(call _r_absolute,$(call _r_get,RUST_FERRITIN_HOME,$1))))
_r_doc_env = $(call _r_ferritin_env,$1) $(if $(_r_offline_tool),$(call _r_local_env,CARGO_NET_OFFLINE,true)) $(if $1,$(call _r_local_env,CARGO_TARGET_DIR,$(call _r_doc_cache,$1,ferritin)))
_r_doc_all_eff = $(or $(_r_doc_all),$(call _r_true,RUST_DOC_ALL,$1))
_r_doc_docs_eff = $(or $(call _r_get,RUST_DOC_DOCS,$1),$(if $(call _r_doc_all_eff,$1),full))
_r_doc_fmt_flags = $(if $(call _r_get,RUST_DOC_FORMAT,$1),--format $(call _r_q,$(call _r_get,RUST_DOC_FORMAT,$1))) $(if $(call _r_get,RUST_DOC_KIND,$1),--kind $(call _r_q,$(call _r_get,RUST_DOC_KIND,$1)))
_r_doc_get_flags = $(call _r_doc_fmt_flags,$1) $(if $(call _r_doc_all_eff,$1),--recursive) $(if $(call _r_doc_docs_eff,$1),--docs $(call _r_q,$(call _r_doc_docs_eff,$1))) $(call _r_args,$(call _r_get,RUST_DOC_TEXT_FLAGS,$1) $(OPTIONS))
_r_doc_text = $(call _r_doc_env,$1) $(call _r_ferritin_cmd_eff,$1) $(if $1,-l) get $(call _r_q,$2) $(call _r_doc_get_flags,$1)
_r_doc_search = $(call _r_doc_env,$1) $(call _r_ferritin_cmd_eff,$1) $(if $1,-l) search $(call _r_doc_fmt_flags,$1) $(call _r_args,$(call _r_get,RUST_DOC_SEARCH_FLAGS,$1) $(OPTIONS)) $(call _r_q,$2) $(call _r_args,$(RUST_DOC_QUERY))
_r_public_api_env = $(if $(strip $(RUST_PUBLIC_API_VERSION)),$(call _r_tool_path,$(if $(call _r_tool_use_cached,cargo-public-api,$(RUST_PUBLIC_API_VERSION),cargo-public-api,cargo-public-api),$(call _r_tool_dir,cargo-public-api,$(RUST_PUBLIC_API_VERSION))/bin),$(call _r_cargo_home_bin,$1)))
_r_public_api = $(_r_public_api_env) $(if $(_r_offline_tool),$(call _r_local_env,CARGO_NET_OFFLINE,true)) $(call _r_local_env,CARGO_TARGET_DIR,$(call _r_doc_cache,$1,public-api)) $(call _r_doc_cargo,$1) public-api -p $(call _r_field,$1,4) $(call _r_features,$1,BUILD) $(if $(call _r_target,$1),--target $(call _r_q,$(if $(filter %.json,$(call _r_target,$1)),$(call _r_absolute,$(call _r_target,$1)),$(call _r_target,$1)))) $(call _r_args,$(call _r_get,RUST_PUBLIC_API_FLAGS,$1) $(OPTIONS))
_r_doc_item_local = $(or $(call _r_doc_item_slug,$(RUST_DOC_ITEM)),$(if $(filter true,$(RUST_DOC_LOCAL)),$(call _r_valid,$(RUST_CRATE))))
_r_doc_search_local = $(or $(call _r_doc_item_slug,$(RUST_DOC_CRATE)),$(if $(filter true,$(RUST_DOC_LOCAL)),$(call _r_valid,$(RUST_CRATE))))

.PHONY: $(_r_p)_tool-ferritin $(_r_p)_tool-public-api
$(_r_p)_tool-ferritin:
	@$(_r_plus)$(if $(strip $(FERRITIN)),,$(error Missing FERRITIN))$(call _r_tool_ensure,ferritin,$(RUST_FERRITIN_VERSION),ferritin,$(FERRITIN),RUST_FERRITIN_VERSION)
$(_r_p)_tool-public-api:
	@$(_r_plus)$(call _r_tool_ensure,cargo-public-api,$(RUST_PUBLIC_API_VERSION),cargo-public-api,cargo-public-api,RUST_PUBLIC_API_VERSION)

.PHONY: $(_r_p)doc-json $(call _r_list,doc-json,$(RUST_CRATE_SLUGS))
$(RUST_TARGET_PREFIX)doc-json: $(_r_require) $(call _r_list,doc-json,$(_r_doc_libs)) ## Emit nightly rustdoc JSON under RUST_DOC_JSON_DIR. Accepts .<slug>.
$(foreach s,$(RUST_CRATE_SLUGS),$(eval $(_r_p)doc-json.$s: $(call _r_pre,$s) $(call _r_deps,$s))$(eval $(_r_p)doc-text.$s $(_r_p)doc-search.$s: $(call _r_pre,$s) $(if $(filter $s,$(RUST_CRATE_SLUGS_NO_LIB) $(RUST_CRATE_SLUGS_NO_DOC)),,$(call _r_ferritin_dep,$s)))$(eval $(_r_p)public-api.$s: $(call _r_pre,$s) $(if $(filter $s,$(RUST_CRATE_SLUGS_NO_LIB)),,$(_r_p)_tool-public-api)))
ifneq ($(strip $(RUST_CRATE_SLUGS)),)
$(call _r_list,doc-json,$(RUST_CRATE_SLUGS)): $(_r_p)doc-json.%:
	@$(if $(filter $*,$(RUST_CRATE_SLUGS_NO_LIB) $(RUST_CRATE_SLUGS_NO_DOC)),$(call _r_skip,doc-json,$*),$(_r_require_cargo)$(call _r_doc_nightly_check,$*,doc-json)$(call _r_mkdir,$(RUST_DOC_JSON_DIR)))
	@$(if $(filter $*,$(RUST_CRATE_SLUGS_NO_LIB) $(RUST_CRATE_SLUGS_NO_DOC)),,$(call _r_mkdir,$(call _r_doc_cache,$*,json)))
	@$(if $(filter $*,$(RUST_CRATE_SLUGS_NO_LIB) $(RUST_CRATE_SLUGS_NO_DOC)),,$(_r_plus)$(call _r_cd,$(call _r_ws,$*)) $(call _r_call,RUST_DOC_JSON,$*,$(call _r_target,$*)))
	@$(if $(filter $*,$(RUST_CRATE_SLUGS_NO_LIB) $(RUST_CRATE_SLUGS_NO_DOC)),,$(call rust_copy_if_changed,$(call _r_doc_json_emitted,$*),$(call rust_doc_json_path,$*)))
endif

# Render once after all selected crates finish so parallel builds cannot
# interleave their output. Only JSON produced by this invocation is read.
_r_api_libs := $(filter-out $(RUST_CRATE_SLUGS_NO_LIB) $(RUST_CRATE_SLUGS_NO_DOC),$(RUST_CRATE_SLUGS))
_r_api_order := $(_r_doc_libs) $(filter-out $(_r_doc_libs),$(_r_api_libs))
_r_api_inputs = $(patsubst $(_r_p)doc-json.%,%,$(filter $(_r_p)doc-json.%,$^))
.PHONY: $(_r_p)api $(_r_p)api-all $(call _r_list,api,$(_r_api_libs))
$(RUST_TARGET_PREFIX)api: $(_r_require) $(call _r_list,doc-json,$(_r_doc_libs)) ## Print documented public Rust declarations. Select a module with RUST_API_MODULE=path.
$(RUST_TARGET_PREFIX)api-all: $(_r_require) $(call _r_list,doc-json,$(_r_api_order)) ## Print documented public declarations for every project library.
##+ $(RUST_TARGET_PREFIX)api.<slug>: Print one library's public declarations and docs, optionally limited to RUST_API_MODULE.
$(foreach s,$(_r_api_libs),$(eval $(_r_p)api.$s: $(_r_p)doc-json.$s))
$(_r_p)api $(_r_p)api-all $(call _r_list,api,$(_r_api_libs)):
	@$(if $(_r_api_inputs),,$(error No documentable Rust library for $@))$(_r_tool_cargo) run --quiet --locked $(if $(_r_offline_tool),--offline) --manifest-path $(call _r_q,$(RUST_API_MANIFEST)) --target-dir $(call _r_q,$(RUST_OUT_DIR)/doc-cache/outline) -- $(if $(RUST_API_MODULE),--module $(call _r_q,$(RUST_API_MODULE))) $(foreach s,$(_r_api_inputs),$(call _r_q,$(call rust_doc_json_path,$s)))

.PHONY: $(_r_p)doc-text $(_r_p)doc-all $(call _r_list,doc-text,$(RUST_CRATE_SLUGS)) $(call _r_list,doc-all,$(RUST_CRATE_SLUGS))
$(RUST_TARGET_PREFIX)doc-text: ## Render textual/Markdown docs via ferritin (go doc equivalent). Accepts .<slug> and RUST_DOC_ITEM.
ifeq ($(strip $(RUST_DOC_ITEM)),)
$(_r_p)doc-text: $(_r_require) $(call _r_list,doc-text,$(_r_doc_libs))
else
$(_r_p)doc-text: $(call _r_ferritin_dep,$(_r_doc_item_local)) $(if $(_r_doc_item_local),$(call _r_pre,$(_r_doc_item_local)))
	@$(if $(_r_doc_item_local),$(call _r_doc_ferritin_check,$(_r_doc_item_local),doc-text)$(call _r_mkdir,$(call _r_doc_cache,$(_r_doc_item_local),ferritin)))
	@$(_r_plus)$(call _r_cd,$(if $(_r_doc_item_local),$(call _r_ws,$(_r_doc_item_local)),$(PROJECT_ROOT))) $(call _r_call,RUST_DOC_TEXT,$(_r_doc_item_local),$(if $(_r_doc_item_local),$(call _r_doc_path,$(call rust_library_name,$(_r_doc_item_local)),$(RUST_DOC_ITEM)),$(call _r_doc_strip_root,$(RUST_DOC_ITEM))))
endif
$(_r_p)doc-all: _r_doc_all := true
$(RUST_TARGET_PREFIX)doc-all: $(_r_p)doc-text ## Render full recursive textual/Markdown docs via ferritin (go doc -all). Accepts .<slug>.
##+ $(RUST_TARGET_PREFIX)doc-text.<slug>: Render textual/Markdown docs for one crate (RUST_DOC_ITEM, RUST_DOC_ALL=true).
##+ $(RUST_TARGET_PREFIX)doc-all.<slug>: Render full recursive textual/Markdown docs for one crate.
ifneq ($(strip $(RUST_CRATE_SLUGS)),)
$(call _r_list,doc-text,$(RUST_CRATE_SLUGS)): $(_r_p)doc-text.%:
	@$(if $(filter $*,$(RUST_CRATE_SLUGS_NO_LIB) $(RUST_CRATE_SLUGS_NO_DOC)),$(call _r_skip,doc-text,$*),$(call _r_doc_ferritin_check,$*,doc-text)$(call _r_mkdir,$(call _r_doc_cache,$*,ferritin)))
	@$(if $(filter $*,$(RUST_CRATE_SLUGS_NO_LIB) $(RUST_CRATE_SLUGS_NO_DOC)),,$(_r_plus)$(call _r_cd,$(call _r_ws,$*)) $(call _r_call,RUST_DOC_TEXT,$*,$(call _r_doc_path,$(call rust_library_name,$*),$(RUST_DOC_ITEM))))
$(foreach s,$(RUST_CRATE_SLUGS),$(eval $(_r_p)doc-all.$s: _r_doc_all := true)$(eval $(_r_p)doc-all.$s: $(_r_p)doc-text.$s))
endif

.PHONY: $(_r_p)doc-search $(call _r_list,doc-search,$(RUST_CRATE_SLUGS))
$(RUST_TARGET_PREFIX)doc-search: ## Search textual docs via ferritin for RUST_DOC_QUERY (optional RUST_DOC_CRATE or .<slug>).
ifeq ($(strip $(RUST_DOC_CRATE)),)
$(_r_p)doc-search: $(_r_require) $(call _r_list,doc-search,$(_r_doc_libs))
else
$(_r_p)doc-search: $(call _r_ferritin_dep,$(_r_doc_search_local)) $(if $(_r_doc_search_local),$(call _r_pre,$(_r_doc_search_local)))
	@$(if $(strip $(RUST_DOC_QUERY)),,$(error Set RUST_DOC_QUERY=<query>))$(if $(_r_doc_search_local),$(call _r_doc_ferritin_check,$(_r_doc_search_local),doc-search)$(call _r_mkdir,$(call _r_doc_cache,$(_r_doc_search_local),ferritin)))
	@$(_r_plus)$(call _r_cd,$(if $(_r_doc_search_local),$(call _r_ws,$(_r_doc_search_local)),$(PROJECT_ROOT))) $(call _r_call,RUST_DOC_SEARCH,$(_r_doc_search_local),$(call _r_doc_strip_root,$(RUST_DOC_CRATE)))
endif
##+ $(RUST_TARGET_PREFIX)doc-search.<slug>: Search one local crate for RUST_DOC_QUERY.
ifneq ($(strip $(RUST_CRATE_SLUGS)),)
$(call _r_list,doc-search,$(RUST_CRATE_SLUGS)): $(_r_p)doc-search.%:
	@$(if $(filter $*,$(RUST_CRATE_SLUGS_NO_LIB) $(RUST_CRATE_SLUGS_NO_DOC)),$(call _r_skip,doc-search,$*),$(if $(strip $(RUST_DOC_QUERY)),,$(error Set RUST_DOC_QUERY=<query>))$(call _r_doc_ferritin_check,$*,doc-search)$(call _r_mkdir,$(call _r_doc_cache,$*,ferritin)))
	@$(if $(filter $*,$(RUST_CRATE_SLUGS_NO_LIB) $(RUST_CRATE_SLUGS_NO_DOC)),,$(_r_plus)$(call _r_cd,$(call _r_ws,$*)) $(call _r_call,RUST_DOC_SEARCH,$*,$(call rust_library_name,$*)))
endif

.PHONY: $(_r_p)public-api $(call _r_list,public-api,$(RUST_CRATE_SLUGS))
$(RUST_TARGET_PREFIX)public-api: $(_r_require) $(call _r_list,public-api,$(filter-out $(RUST_CRATE_SLUGS_NO_LIB),$(RUST_DEFAULT_SLUGS))) ## Export all public signatures, parameter names and impls. Accepts .<slug>. Use RUST_PUBLIC_API_FLAGS=-sss for compact output.
##+ $(RUST_TARGET_PREFIX)public-api.<slug>: Print or diff one crate's public API (e.g. OPTIONS="diff latest").
ifneq ($(strip $(RUST_CRATE_SLUGS)),)
$(call _r_list,public-api,$(RUST_CRATE_SLUGS)): $(_r_p)public-api.%:
	@$(if $(filter $*,$(RUST_CRATE_SLUGS_NO_LIB)),$(call _r_skip,public-api,$*),$(call _r_doc_nightly_check,$*,public-api)$(call _r_mkdir,$(call _r_doc_cache,$*,public-api)))
	@$(if $(filter $*,$(RUST_CRATE_SLUGS_NO_LIB)),,$(_r_plus)$(call _r_cd,$(call _r_ws,$*)) $(call _r_call,RUST_PUBLIC_API,$*))
endif

##@ [Rust] Other Targets

define _r_probe
@echo $(call _r_q,$1 - $(or $(call _r_which,$1),absent) $(if $(and $(call _r_which,$1),$(if $(_r_dry),,1)),$(or $(shell $(if $(filter cargo-%,$1),$(RUST_CARGO_CMD) $(patsubst cargo-%,%,$1),$(call _r_q,$1)) --version 2>$(_r_null)),unavailable)))

endef
.PHONY: $(_r_p)tools
$(RUST_TARGET_PREFIX)tools: ## Report tool paths and versions without installing anything.
	$(call _r_probe,$(CARGO))
	$(call _r_probe,$(RUSTC))
	$(call _r_probe,$(RUSTUP))
	$(foreach t,$(RUST_TOOLS),$(call _r_probe,$t))

# Print defined variables only. Keep recipe names out of the global namespace.
define _r_debug
@echo $1=$(call escape_command_arg,$($1))

endef
.PHONY: $(_r_p)debug-vars
$(RUST_TARGET_PREFIX)debug-vars: ## Show discovery, prefixes and configured variables.
	$(foreach v,$($(_r_v)DEBUG_VARS),$(if $(filter undefined,$(origin $v)),,$(call _r_debug,$v)))

# If Go supplied the recipe on 3.81, its newer define syntax may have left
# the exported script empty. Supply just the missing body in that case.
ifneq ($(SKIP_FURTHER_MAKEFILE_HELP),true)
SKIP_FURTHER_MAKEFILE_HELP := true
.PHONY: help h
h: help ## Alias for help.
help: ## Display this help.
ifeq ($(IS_WINDOWS),true)
	@echo Rust targets - append .slug for a single crate
	@$(foreach v,$(_r_catalog),echo $(_r_p)$v$(_r_nl))
else
	@export MAKEFILE_LIST=$(call escape_command_arg,$(MAKEFILE_LIST)); $(MAKEFILE_HELP_SCRIPT)
endif
endif
ifeq ($(IS_WINDOWS),false)
ifndef _MAKEFILE_HELP_SCRIPT
# Expand prefixes and file names when help runs, after all includes.
define _MAKEFILE_HELP_SCRIPT
set -eu
color=0
pager=cat
if test -t 1; then
	if command -v less >/dev/null 2>&1; then pager='less -R'
	elif command -v more >/dev/null 2>&1; then pager=more
	fi
	if test "$$pager" != more && command -v tput >/dev/null 2>&1 && test "$$(tput colors 2>/dev/null || echo 0)" -gt 0; then color=1; fi
fi
if ! command -v awk >/dev/null 2>&1 || ! command -v sed >/dev/null 2>&1; then
	printf '%s\n' $(call _r_args,$(addprefix $(_r_p),$(_r_catalog)))
	exit 0
fi
text=$$(awk -v color="$$color" -v base=$(call _r_q,$(PROJECT_ROOT)/) '
BEGIN {
	if(color){b="\033[1m"; c="\033[36m"; e="\033[0m"; u="\033[4m"}
	printf "\nUsage:\n  %s %s<target>%s\n","$(notdir $(MAKE))",c,e
}
function item(k,v){sub(/^ +/,"",v);printf "  %s%-35s%s %s\n",c,k,e,v}
function notes(k){if(doc[k]!="")printf "\n%s%s:%s\n%s",u,k,e,doc[k]}
FNR==1 {
	skip=seen[FILENAME]++; mark=block=0; file=FILENAME
	if(index(file,base)==1) file=substr(file,length(base)+1)
	if(tolower(file)=="makefile") file="Makefile"
}
skip{next}
{ sub(/\r$$/,"") }
mark && /^# ---$$/{block=1;mark=0;if(!have[file]++)order[++n]=file;else doc[file]=doc[file] "\n";next}
{mark=0}
/^# Usage$$/{mark=1;next}
block && /^#/{sub(/^# ?/,"");doc[file]=doc[file] "  " $$0 "\n";next}
{block=0}
/^##@ /{printf "\n%s%s%s\n",b,substr($$0,5),e;next}
/^##[+] .*:/{sub(/^##[+] */,"");p=index($$0,":");item(substr($$0,1,p-1),substr($$0,p+1));next}
/^[$$()a-zA-Z0-9._%-]+:.*##/{item(substr($$0,1,index($$0,":")-1),substr($$0,index($$0,"##")+2))}
END{if(n){printf "\n%sNotes%s\n",b,e;notes("Makefile");for(i=1;i<=n;i++)if(order[i]!="Makefile")notes(order[i])}}
' $(call _r_args,$(sort $(MAKEFILE_LIST))))
printf '%s\n' "$$text" | sed $(foreach v,$(sort GO_TARGET_PREFIX SWIFT_TARGET_PREFIX RUST_TARGET_PREFIX $(MAKEFILE_TARGET_PREFIXES)),-e $(call _r_q,s|[$$]($v)|$(subst &,\&,$($v))|g)) | $$pager
endef
export _MAKEFILE_HELP_SCRIPT
endif
MAKEFILE_HELP_SCRIPT ?= eval "$$_MAKEFILE_HELP_SCRIPT"
endif

# ---

# misc targets users can ignore
# A dummy for implicit rules in project.mk. Real artifacts never depend on it.
.PHONY: $(_r_p)FORCE
$(RUST_TARGET_PREFIX)FORCE: ## Force an implicit project rule to run.


