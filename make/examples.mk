# make/examples.mk: generated code for the programs under examples/, which all
# serve or use the library API of tests/fixtures/library.proto, and for the
# packages that they have in common. None of it is tracked. What the TypeScript
# packages need is made by ts.mk.

EXAMPLES_DIR ?= $(PROJECT_ROOT)/examples

_examples_protos = $(PROJECT_ROOT)/buf.fixtures.yaml $(PROJECT_ROOT)/buf.lock \
	$(wildcard $(PROJECT_ROOT)/proto/authz/v1/*.proto $(PROJECT_ROOT)/tests/fixtures/library*.proto)
_examples_go_core = $(EXAMPLES_DIR)/go-authz
_examples_go = $(EXAMPLES_DIR)/go-server
_examples_rust = $(EXAMPLES_DIR)/rust-server/api.pb

##@ Example Targets

.PHONY: examples.generate examples.clean
examples.generate: $(_examples_go_core)/authzv1/.stamp $(_examples_go)/internal/gen/.stamp $(_examples_rust) ts.generate ts.build ## Generate the code that the examples need.

examples.clean: ts.clean ## Remove the generated code of the examples.
	@rm -rf "$(_examples_go_core)/authzv1" "$(_examples_go)/internal/gen" "$(_examples_rust)"

$(_examples_go_core)/authzv1/.stamp: $(_examples_go_core)/buf.gen.yaml $(_examples_go_core)/go.mod $(_examples_go_core)/go.sum $(_examples_protos)
	cd "$(PROJECT_ROOT)" && $(BUF) $(BUF_FLAGS) generate . --config buf.fixtures.yaml --template examples/go-authz/buf.gen.yaml \
		-o examples/go-authz --path proto/authz/v1
	@touch "$@"

$(_examples_go)/internal/gen/.stamp: $(_examples_go)/buf.gen.yaml $(_examples_go)/go.mod $(_examples_go)/go.sum $(_examples_protos) | $(_examples_go_core)/authzv1/.stamp
	cd "$(PROJECT_ROOT)" && $(BUF) $(BUF_FLAGS) generate . --config buf.fixtures.yaml --template examples/go-server/buf.gen.yaml \
		-o examples/go-server --path tests/fixtures/library.proto --path tests/fixtures/library_options.proto
	@touch "$@"

$(_examples_rust): $(_examples_protos)
	cd "$(PROJECT_ROOT)" && $(BUF) $(BUF_FLAGS) build --config buf.fixtures.yaml --exclude-source-info --as-file-descriptor-set \
		-o "$@" --path proto/authz/v1/permission_context.proto --path tests/fixtures/library.proto

# Whatever reads the sources needs the generated code first. The Makefile tells
# rust.mk the same of the Rust server.
_examples_go_targets = $(foreach t,build vet staticcheck betteralign deadcode test cover fix,$(GO_TARGET_PREFIX)$(t).examples.$(1))
$(call _examples_go_targets,go-authz): $(_examples_go_core)/authzv1/.stamp
$(call _examples_go_targets,go-server): $(_examples_go)/internal/gen/.stamp
