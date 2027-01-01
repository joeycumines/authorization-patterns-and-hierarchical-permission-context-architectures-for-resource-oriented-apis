# make/fixtures.mk: deterministic FileDescriptorSet fixtures compiled by Buf.
# Uses Buf's standard well-known types and the pinned googleapis dependency;
# protoc is not required.

FIXTURES_DIR ?= $(PROJECT_ROOT)/tests/fixtures
FIXTURES_OUT ?= $(PROJECT_ROOT)/.rust-out/fixtures
PROTO_SCHEMAS := $(wildcard $(PROJECT_ROOT)/proto/authz/v1/*.proto)
FIXTURE_CONFIG_DEPS := $(PROJECT_ROOT)/buf.fixtures.yaml $(PROJECT_ROOT)/buf.get.yaml $(PROJECT_ROOT)/buf.lock $(PROTO_SCHEMAS)

FIXTURES_PLAIN := widgets suite edition walkthrough delegation \
	archetypes archetypes_core archetypes_custom archetypes_batch_admin archetypes_ops partials prelude wellknown library
FIXTURES_PBS := $(addprefix $(FIXTURES_DIR)/,$(addsuffix .pb,$(FIXTURES_PLAIN))) $(FIXTURES_DIR)/get.pb

##@ Fixture Targets

.PHONY: fixtures fixtures.clean fixtures.check
fixtures: $(FIXTURES_PBS) ## Regenerate all test descriptor fixtures with Buf.
	@printf 'Fixtures up to date: %s files\n' "$(words $(FIXTURES_PBS))"

fixtures.clean: ## Remove temporary fixture build inputs and outputs.
	@rm -rf "$(FIXTURES_OUT)"

fixtures.check: $(FIXTURES_OUT)/get/widgets.proto $(FIXTURE_CONFIG_DEPS) | $(FIXTURES_OUT) ## Verify checked-in fixtures match Buf regeneration.
	@set -euo pipefail; \
	tmp="$$(mktemp -d)"; \
	trap 'rm -rf "$$tmp"' EXIT; \
	for spec in $(FIXTURES_PLAIN); do \
		$(BUF) $(BUF_FLAGS) --error-format=$(BUF_ERROR_FORMAT) build --config buf.fixtures.yaml \
			--exclude-source-info --as-file-descriptor-set -o "$$tmp/$$spec.pb" \
			--path "tests/fixtures/$$spec.proto"; \
		cmp "$$tmp/$$spec.pb" "$(FIXTURES_DIR)/$$spec.pb" || { \
			printf 'Fixture %s differs from Buf regeneration; run gmake fixtures.\n' "$$spec.pb" >&2; \
			exit 1; \
		}; \
	done; \
	$(BUF) $(BUF_FLAGS) --error-format=$(BUF_ERROR_FORMAT) build --config buf.get.yaml \
		--exclude-source-info --as-file-descriptor-set -o "$$tmp/get.pb" \
		--path .rust-out/fixtures/get/widgets.proto; \
	cmp "$$tmp/get.pb" "$(FIXTURES_DIR)/get.pb" || { \
		printf 'Fixture get.pb differs from Buf regeneration; run gmake fixtures.\n' >&2; \
		exit 1; \
	}; \
	printf 'Fixtures match Buf regeneration: %s files\n' "$(words $(FIXTURES_PBS))"

$(FIXTURES_OUT)/get/widgets.proto: $(FIXTURES_DIR)/widgets.proto | $(FIXTURES_OUT)/get
	@sed '/^  rpc ListWidgets(/,/^  }$$/d' "$<" > "$@.tmp"
	@mv "$@.tmp" "$@"

$(FIXTURES_OUT)/get $(FIXTURES_OUT):
	@mkdir -p "$@"

$(FIXTURES_DIR)/get.pb: $(FIXTURES_OUT)/get/widgets.proto $(FIXTURE_CONFIG_DEPS) | $(FIXTURES_OUT)
	@$(BUF) $(BUF_FLAGS) --error-format=$(BUF_ERROR_FORMAT) build --config buf.get.yaml --exclude-source-info --as-file-descriptor-set -o "$@.tmp" --path .rust-out/fixtures/get/widgets.proto
	@mv "$@.tmp" "$@"

$(FIXTURES_DIR)/%.pb: $(FIXTURES_DIR)/%.proto $(FIXTURE_CONFIG_DEPS) | $(FIXTURES_OUT)
	@$(BUF) $(BUF_FLAGS) --error-format=$(BUF_ERROR_FORMAT) build --config buf.fixtures.yaml --exclude-source-info --as-file-descriptor-set -o "$@.tmp" --path tests/fixtures/$*.proto
	@mv "$@.tmp" "$@"
