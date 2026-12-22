# make/aip.mk: Google API Improvement Proposal checks and api-linter tooling.
# The linter module lives in hack/google-api-linter and is invoked with the
# Go tool directive so no unpinned global binary is required. The local AIP
# checkout is used for implementation reference and contract checks.

AIP_DIR ?= $(HOME)/dev/google.aip.dev
API_LINTER_GO_DIR ?= $(PROJECT_ROOT)/hack/google-api-linter
API_LINTER_CONFIG ?= $(PROJECT_ROOT)/google-api-linter.yaml
API_LINTER_TOOL ?= github.com/googleapis/api-linter/cmd/api-linter
GOOGLEAPIS_BUF_MODULE ?= buf.build/googleapis/googleapis

##@ Protobuf and AIP Targets

.PHONY: proto proto-lint proto-check
proto: buf.build proto-lint ## Build and lint the API protobuf schemas.
proto-lint: buf.lint google-api-linter ## Run Buf lint and Google's api-linter.
proto-check: buf.check proto-lint ## Run Buf breaking checks and both linters.

.PHONY: aip.dir aip.check
aip.dir: ## Print the local AIP reference checkout path.
	@printf '%s\n' "$(AIP_DIR)"

aip.check: ## Verify the local AIP reference checkout is available.
	@test -d "$(AIP_DIR)/aip/general" || { \
		printf 'Missing local AIP checkout at %s (expected %s/aip/general)\n' "$(AIP_DIR)" "$(AIP_DIR)" >&2; \
		exit 1; \
	}

.PHONY: google-api-linter
google-api-linter: ## Lint authz schemas with Google's api-linter.
	@set -euo pipefail; \
	tmp="$$(mktemp -d)"; \
	trap 'rm -rf "$$tmp"' EXIT; \
	$(BUF) $(BUF_FLAGS) export $(BUF_INPUT) --output "$$tmp"; \
	$(BUF) $(BUF_FLAGS) export $(GOOGLEAPIS_BUF_MODULE) --output "$$tmp"; \
	files=( $$(find "$$tmp/authz" -name '*.proto' -print | sort) ); \
	test "$${#files[@]}" -gt 0 || { printf 'No authz proto files exported\n' >&2; exit 1; }; \
	if ! go -C "$(API_LINTER_GO_DIR)" tool "$(API_LINTER_TOOL)" \
		--config="$(API_LINTER_CONFIG)" --output-format=github \
		--set-exit-status --proto-path="$$tmp" "$${files[@]}" | \
		sed 's/^::error file=/::error file=proto\//'; then \
		printf '::error::Google api-linter reported issues\n' >&2; \
		exit 1; \
	fi
