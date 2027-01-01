# make/buf.mk: GNU Make interface to the Buf CLI.
# Refined from the ExactMac buf.mk module for this repository's proto module
# and descriptor-generation needs. All settings are overridable via
# config.mk, project.mk or the environment.

BUF ?= buf
BUF_FLAGS ?=
BUF_INPUT ?= .
BUF_ERROR_FORMAT ?= text

BUF_LINT_FLAGS ?=
BUF_FORMAT_FLAGS ?= -w
BUF_BUILD_FLAGS ?=
BUF_GENERATE_FLAGS ?= --template $(PROJECT_ROOT)/buf.gen.yaml
BUF_BREAKING_FLAGS ?=
BUF_BREAKING_AGAINST ?=
BUF_EXPORT_FLAGS ?=
BUF_EXPORT_OUTPUT ?= $(PROJECT_ROOT)/.rust-out/proto/export
BUF_DESCRIPTOR_SET ?= $(PROJECT_ROOT)/.rust-out/proto/authz_descriptors.pb
BUF_DEP_FLAGS ?=
BUF_PLUGIN_FLAGS ?=
BUF_CONFIG_FLAGS ?=
BUF_LS_FILES_FLAGS ?=
BUF_STATS_FLAGS ?=

BUF_CURL_FLAGS ?= --protocol grpc
BUF_CURL_METHOD ?=
BUF_CURL_SERVER ?=
BUF_AGENT_FLAGS ?= --bind 127.0.0.1 --port 8080

# The check plugin of this repository, and what it checks: whole modules, and
# files that are linted alone because they repeat each other's packages.
BUF_PLUGIN_CRATE ?= buf-plugin-authz
BUF_PLUGIN_CONFIG ?= buf.plugin.yaml
BUF_PLUGIN_MODULES ?= proto
BUF_PLUGIN_FILES ?= $(filter-out $(BUF_PLUGIN_LIBRARY),$(patsubst $(PROJECT_ROOT)/%,%,$(wildcard $(PROJECT_ROOT)/tests/fixtures/*.proto)))
# These have options of their own, which buf.library.yaml names.
BUF_PLUGIN_LIBRARY ?= tests/fixtures/library.proto tests/fixtures/library_options.proto

##@ Buf Targets

.PHONY: buf.format buf.fmt
buf.format: ## Format protobuf files in-place using 'buf format'.
	$(BUF) $(BUF_FLAGS) --error-format=$(BUF_ERROR_FORMAT) format $(BUF_FORMAT_FLAGS) $(BUF_INPUT)

buf.fmt: buf.format ## Alias for buf.format.

.PHONY: buf.lint
buf.lint: ## Lint protobuf files using 'buf lint'.
	$(BUF) $(BUF_FLAGS) --error-format=$(BUF_ERROR_FORMAT) lint $(BUF_LINT_FLAGS) $(BUF_INPUT)

.PHONY: buf.plugin-check
buf.plugin-check: $(RUST_TARGET_PREFIX)build.$(BUF_PLUGIN_CRATE) ## Lint the schemas and fixtures with this repository's plugin.
	@set -euo pipefail; \
	export PATH="$(dir $(call rust_artifact_path,$(BUF_PLUGIN_CRATE),bin)):$$PATH"; \
	lint() { $(BUF) $(BUF_FLAGS) --error-format=$(BUF_ERROR_FORMAT) lint --config "$${config:-$(BUF_PLUGIN_CONFIG)}" "$$@"; }; \
	for module in $(BUF_PLUGIN_MODULES); do lint "$$module"; done; \
	for file in $(BUF_PLUGIN_FILES); do lint --path "$$file"; done; \
	config=buf.library.yaml lint $(BUF_PLUGIN_LIBRARY:%=--path %); \
	printf 'The plugin accepts %s modules and %s files\n' "$(words $(BUF_PLUGIN_MODULES))" "$(words $(BUF_PLUGIN_FILES) $(BUF_PLUGIN_LIBRARY))"

.PHONY: buf.breaking
buf.breaking: ## Check for breaking changes (requires BUF_BREAKING_AGAINST to be set).
	@$(if $(BUF_BREAKING_AGAINST),, \
		$(error ERROR: BUF_BREAKING_AGAINST is not set. Example: gmake buf.breaking BUF_BREAKING_AGAINST=.#branch=main))
	$(BUF) $(BUF_FLAGS) --error-format=$(BUF_ERROR_FORMAT) breaking $(BUF_BREAKING_FLAGS) --against $(BUF_BREAKING_AGAINST) $(BUF_INPUT)

.PHONY: buf.build
buf.build: ## Build protobuf files and validate sources.
	$(BUF) $(BUF_FLAGS) --error-format=$(BUF_ERROR_FORMAT) build $(BUF_BUILD_FLAGS) -o /dev/null $(BUF_INPUT)

.PHONY: buf.generate
buf.generate: ## Generate code from protobuf files using 'buf generate'.
	$(BUF) $(BUF_FLAGS) --error-format=$(BUF_ERROR_FORMAT) generate $(BUF_GENERATE_FLAGS) $(BUF_INPUT)

.PHONY: buf.check
buf.check: buf.lint buf.breaking ## Run all checks (lint and breaking).

.PHONY: buf.all
buf.all: buf.build buf.lint buf.format ## Run all non-breaking buf targets.

.PHONY: buf.dep
buf.dep: buf.dep.graph ## Display the dependency graph.

.PHONY: buf.dep.graph
buf.dep.graph: ## Print the dependency graph from buf.lock.
	$(BUF) $(BUF_FLAGS) dep graph $(BUF_DEP_FLAGS) $(BUF_INPUT)

.PHONY: buf.dep.prune
buf.dep.prune: ## Prune unused dependencies from buf.lock.
	$(BUF) $(BUF_FLAGS) dep prune $(BUF_DEP_FLAGS) $(BUF_INPUT)

.PHONY: buf.dep.update
buf.dep.update: ## Update dependencies in buf.lock.
	$(BUF) $(BUF_FLAGS) dep update $(BUF_DEP_FLAGS) $(BUF_INPUT)

.PHONY: buf.plugin
buf.plugin: buf.plugin.prune buf.plugin.update ## Prune and update buf.lock plugins.

.PHONY: buf.plugin.prune
buf.plugin.prune: ## Prune unused plugins from buf.lock.
	$(BUF) $(BUF_FLAGS) plugin prune $(BUF_PLUGIN_FLAGS) $(BUF_INPUT)

.PHONY: buf.plugin.update
buf.plugin.update: ## Update plugins in buf.lock.
	$(BUF) $(BUF_FLAGS) plugin update $(BUF_PLUGIN_FLAGS) $(BUF_INPUT)

.PHONY: buf.update
buf.update: buf.dep.update buf.plugin.update ## Update all dependencies and plugins in buf.lock.

.PHONY: buf.config
buf.config: buf.config.ls-lint-rules buf.config.ls-breaking-rules buf.config.ls-modules ## List configuration details.

.PHONY: buf.config.ls-lint-rules
buf.config.ls-lint-rules: ## List available lint rules.
	$(BUF) $(BUF_FLAGS) config ls-lint-rules $(BUF_CONFIG_FLAGS)

.PHONY: buf.config.ls-breaking-rules
buf.config.ls-breaking-rules: ## List available breaking change rules.
	$(BUF) $(BUF_FLAGS) config ls-breaking-rules $(BUF_CONFIG_FLAGS)

.PHONY: buf.config.ls-modules
buf.config.ls-modules: ## List configured modules.
	$(BUF) $(BUF_FLAGS) config ls-modules $(BUF_CONFIG_FLAGS)

.PHONY: buf.ls-files
buf.ls-files: ## List all protobuf files known to buf.
	$(BUF) $(BUF_FLAGS) ls-files $(BUF_LS_FILES_FLAGS) $(BUF_INPUT)

.PHONY: buf.stats
buf.stats: ## Get statistics for protobuf files.
	$(BUF) $(BUF_FLAGS) --error-format=$(BUF_ERROR_FORMAT) stats $(BUF_STATS_FLAGS) $(BUF_INPUT)

.PHONY: buf.export
buf.export: ## Export .proto files to BUF_EXPORT_OUTPUT.
	@rm -rf "$(BUF_EXPORT_OUTPUT)"
	@mkdir -p "$(BUF_EXPORT_OUTPUT)"
	$(BUF) $(BUF_FLAGS) export $(BUF_EXPORT_FLAGS) -o "$(BUF_EXPORT_OUTPUT)" $(BUF_INPUT)

.PHONY: buf.descriptor-set buf.descriptor-sets
buf.descriptor-set: ## Build a FileDescriptorSet for the configured Buf input.
	@mkdir -p "$(dir $(BUF_DESCRIPTOR_SET))"
	$(BUF) $(BUF_FLAGS) --error-format=$(BUF_ERROR_FORMAT) build --as-file-descriptor-set $(BUF_BUILD_FLAGS) -o "$(BUF_DESCRIPTOR_SET)" $(BUF_INPUT)

buf.descriptor-sets: buf.descriptor-set ## Alias for buf.descriptor-set.

.PHONY: buf.curl
buf.curl: ## Invoke an RPC (requires BUF_CURL_METHOD and BUF_CURL_SERVER).
	@$(if $(BUF_CURL_METHOD),, \
		$(error ERROR: BUF_CURL_METHOD is not set. Example: gmake buf.curl BUF_CURL_METHOD=//pkg.Service/Method ...))
	@$(if $(BUF_CURL_SERVER),, \
		$(error ERROR: BUF_CURL_SERVER is not set. Example: gmake buf.curl BUF_CURL_SERVER=localhost:8080 ...))
	$(BUF) $(BUF_FLAGS) curl $(BUF_CURL_FLAGS) --server $(BUF_CURL_SERVER) $(BUF_CURL_METHOD)

.PHONY: buf.beta.studio-agent
buf.beta.studio-agent: ## Run the Buf Studio agent (beta).
	$(BUF) $(BUF_FLAGS) beta studio-agent $(BUF_AGENT_FLAGS)

.PHONY: buf.clean
buf.clean: ## Remove generated Buf outputs.
	@rm -rf "$(BUF_EXPORT_OUTPUT)" "$(BUF_DESCRIPTOR_SET)"
