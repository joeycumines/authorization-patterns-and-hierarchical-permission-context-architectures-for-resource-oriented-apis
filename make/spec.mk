# make/spec.mk: run the normative index.html JavaScript regression checks
# in a real browser through Playwright.

SPEC_DIR ?= $(PROJECT_ROOT)/tests/spec
INDEX_HTML ?= $(PROJECT_ROOT)/index.html
SPEC_JS_SCRIPT ?= $(SPEC_DIR)/index.mjs
NODE ?= node
NPM ?= npm
PLAYWRIGHT_PACKAGE_MARKER ?= $(SPEC_DIR)/node_modules/playwright/package.json
PLAYWRIGHT_CLI ?= $(SPEC_DIR)/node_modules/.bin/playwright

##@ Specification Check Targets

SPEC_MD ?= $(PROJECT_ROOT)/scratch/spec.md

.PHONY: spec-check export-md spec.browsers spec.deps spec.clean spec.distclean
spec-check: spec.browsers ## Run index.html regression checks with Playwright (headless Chromium).
	$(NODE) "$(SPEC_JS_SCRIPT)" "$(INDEX_HTML)"

export-md: spec.browsers ## Write the Markdown edition of index.html to SPEC_MD.
	$(NODE) "$(SPEC_DIR)/export.mjs" "$(INDEX_HTML)" "$(SPEC_MD)"

spec.browsers: spec.deps ## Install the Chromium build matching the pinned Playwright package.
	$(PLAYWRIGHT_CLI) install chromium

spec.deps: $(PLAYWRIGHT_PACKAGE_MARKER) ## Install pinned Playwright runner dependencies.

$(PLAYWRIGHT_PACKAGE_MARKER): $(SPEC_DIR)/package.json $(SPEC_DIR)/package-lock.json
	$(NPM) ci --prefix "$(SPEC_DIR)" --no-audit --no-fund
	@test -f "$@"

spec.clean: ## Remove temporary Playwright output.
	@rm -rf "$(SPEC_DIR)/test-results" "$(SPEC_DIR)/playwright-report"

spec.distclean: spec.clean ## Remove installed Playwright dependencies.
	@rm -rf "$(SPEC_DIR)/node_modules"
