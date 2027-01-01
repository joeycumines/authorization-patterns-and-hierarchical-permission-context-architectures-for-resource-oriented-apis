# make/ts.mk: TypeScript packages with a lockfile. Each has the scripts `check`
# and `test`, and may generate code from this repository's schemas.

NPM ?= npm
TS_PACKAGES ?= examples/ts-authz examples/ts-client
# Those that others here depend on, as they would be installed.
TS_LIBRARIES ?= examples/ts-authz
TS_NPM_CI_FLAGS ?= --ignore-scripts --no-audit --no-fund --prefer-offline
TS_GENERATE_PATHS.examples/ts-authz ?= proto/authz/v1
TS_GENERATE_PATHS.examples/ts-client ?= tests/fixtures/library.proto

##@ TypeScript Targets

.PHONY: ts.all ts.build ts.check ts.test ts.deps ts.generate ts.clean ts.distclean
ts.all: ts.check ts.test ## Check the types of the TypeScript packages and test them.

ts.deps: $(TS_PACKAGES:%=$(PROJECT_ROOT)/%/node_modules/.package-lock.json) ## Install the pinned npm dependencies.

ts.generate: $(TS_PACKAGES:%=$(PROJECT_ROOT)/%/src/gen/.stamp) ## Generate code from the schemas.

ts.build: $(TS_LIBRARIES:%=$(PROJECT_ROOT)/%/dist/.stamp) ## Compile the TypeScript libraries to JavaScript.

ts.check: ts.generate ts.build ## Check the types of the TypeScript packages.
	@set -euo pipefail; for package in $(TS_PACKAGES); do $(NPM) run --silent --prefix "$$package" check; done

ts.test: ts.generate ts.build ## Test the TypeScript packages.
	@set -euo pipefail; for package in $(TS_PACKAGES); do $(NPM) run --silent --prefix "$$package" test; done

ts.clean: ## Remove the generated TypeScript code.
	@rm -rf $(TS_PACKAGES:%="$(PROJECT_ROOT)/%/src/gen") $(TS_LIBRARIES:%="$(PROJECT_ROOT)/%/dist")

ts.distclean: ts.clean ## Remove the installed npm dependencies as well.
	@rm -rf $(TS_PACKAGES:%="$(PROJECT_ROOT)/%/node_modules")

$(PROJECT_ROOT)/%/node_modules/.package-lock.json: $(PROJECT_ROOT)/%/package.json $(PROJECT_ROOT)/%/package-lock.json
	$(NPM) ci --prefix "$(PROJECT_ROOT)/$*" $(TS_NPM_CI_FLAGS)
	@touch "$@"

$(PROJECT_ROOT)/%/src/gen/.stamp: $(PROJECT_ROOT)/%/buf.gen.yaml $(PROJECT_ROOT)/%/node_modules/.package-lock.json \
		$(PROJECT_ROOT)/buf.fixtures.yaml $(PROJECT_ROOT)/buf.lock $(wildcard $(PROJECT_ROOT)/proto/authz/v1/*.proto $(PROJECT_ROOT)/tests/fixtures/library*.proto)
	cd "$(PROJECT_ROOT)" && $(BUF) $(BUF_FLAGS) generate . --config buf.fixtures.yaml --template "$*/buf.gen.yaml" -o "$*" $(TS_GENERATE_PATHS.$*:%=--path %)
	@touch "$@"

$(TS_LIBRARIES:%=$(PROJECT_ROOT)/%/dist/.stamp): $(PROJECT_ROOT)/%/dist/.stamp: $(PROJECT_ROOT)/%/src/gen/.stamp \
		$(PROJECT_ROOT)/%/tsconfig.json $(PROJECT_ROOT)/%/tsconfig.build.json $(wildcard $(TS_LIBRARIES:%=$(PROJECT_ROOT)/%/src/*.ts))
	rm -rf "$(@D)" && $(NPM) run --silent --prefix "$(PROJECT_ROOT)/$*" build
	@touch "$@"
