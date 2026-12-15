SHELL := /bin/bash
.SHELLFLAGS := -euo pipefail -c
D := $(TMPDIR)opencode/authz-ready.6btGuIM7
B := $(TMPDIR)authz-build-BQFFYx9I
export PATH := $(B)/cargo/bin:$(D)/bin:$(PATH)
export OPAMROOT := $(D)/opam
export OPAMSWITCH := v18
export CARGO_HOME := $(D)/miri-cargo
export RUSTUP_HOME := $(B)/rustup
export RUSTUP_AUTO_INSTALL := 0
export RUSTUP_NO_UPDATE_CHECK := 1
export RUSTUP_TOOLCHAIN := nightly-2026-11-25
export LEAN_NUM_THREADS := 6
export MATHLIB_NO_CACHE_ON_UPDATE := 1
export CARGO_NET_OFFLINE := true
export RUSTC_CMD := rustc
export CARGO_CMD := cargo
P := $(D)/probes
SYS := $(D)/strict-extraction/sysroot
CHARON := toolchain/charon/bin/charon
AENEAS := toolchain/aeneas/bin/aeneas
NAME ?= loop-exits
F := toolchain/aeneas/tests/src/$(NAME).rs
BASE := $(P)/$(subst -,_,$(NAME))
OPTIONS ?=
COPTIONS ?=
.PHONY: probe repro ae app lean rust proofs
probe:
	mkdir -p $(P)
	rustc --edition=2024 --crate-type lib --emit=mir=$(BASE).mir $(F)
	rustc --edition=2024 --test -o $(BASE).test $(F) && $(BASE).test
	$(CHARON) rustc --preset aeneas --sysroot $(SYS) --error-on-warnings $(COPTIONS) --dest-file $(BASE).llbc -- --edition=2024 --crate-type lib $(F)
	$(MAKE) -f config.mk repro
repro:
	$(AENEAS) -backend lean -sequential -no-progress-bar -print-error-emitters -dest $(P) $(OPTIONS) $(BASE).llbc
ae:
	(cd toolchain/aeneas && opam exec -- gmake build)
app:
	$(AENEAS) -backend lean -no-progress-bar -print-error-emitters -dest $(P) $(OPTIONS) $(D)/strict-extraction/authz.llbc
lean:
	cd proof && CI=1 lake --no-cache env lean $(OPTIONS)
rust:
	cargo $(OPTIONS)
proofs:
	cd proof && CI=1 lake --no-cache build $(OPTIONS)
.PHONY: extract
extract:
	env -u RUSTC_CMD proof/extract.sh
N := $(D)/staging
L := $(D)/lean-dev
EXTRA ?=
.PHONY: dev-backend dev-probe
dev-backend:
	if [[ ! -d $(L) ]]; then cp -R toolchain/aeneas/backends/lean/.lake/build/lib/lean $(L); fi
	cd proof && CI=1 lake --no-cache env bash -ec 'export LEAN_PATH="$(L):$$LEAN_PATH"; cd ../toolchain/aeneas/backends/lean; for name in $(MODULE); do echo "$$name"; lean -o "$(L)/Aeneas/$$name.olean" "Aeneas/$$name.lean"; done'
dev-probe:
	cd proof && CI=1 lake --no-cache env bash -ec 'export LEAN_PATH="$(L):$$LEAN_PATH"; lean $(OPTIONS)'
.PHONY: next leaf
trial:
	mkdir -p $(N)
	CARGO_TARGET_DIR=$(N)/target $(CHARON) cargo --sysroot $(SYS) --preset aeneas --error-on-warnings --dest-file $(N)/authz.llbc -- --locked --offline --lib --target aarch64-apple-darwin --profile dev
	$(AENEAS) -backend lean -lean-bounded -sequential -no-progress-bar -print-error-emitters -dest $(N) $(N)/authz.llbc
	$(MAKE) -s -f config.mk dev-probe OPTIONS="$(N)/Authz.lean"
next:
	mkdir -p $(N)/AuthzProof
	CARGO_TARGET_DIR=$(N)/target $(CHARON) cargo --sysroot $(SYS) --preset aeneas --no-dedup-serialized-ast --error-on-warnings --dest-file $(N)/authz.llbc -- --locked --offline --lib --target aarch64-apple-darwin --profile dev
	$(AENEAS) -backend lean -lean-bounded -sequential -emit-json -warnings-as-errors -no-progress-bar -print-error-emitters -dest $(N) $(N)/authz.llbc
	python3 proof/inputs.py $(N)
	mv $(N)/Authz.lean $(N)/Generated.lean
	cd proof && CI=1 lake --no-cache env bash -c 'export LEAN_PATH="$(EXTRA)$$LEAN_PATH"; cd $(N); lean -o Generated.olean Generated.lean'
leaf:
	cd proof && CI=1 lake --no-cache env bash -ec 'export LEAN_PATH="$(N):$(EXTRA)$$LEAN_PATH"; for module in $(MODULE); do echo "$$module"; lean -o "$(N)/AuthzProof/$$module.olean" "AuthzProof/$$module.lean"; done'
.PHONY: reduce
reduce:
	cd proof && CI=1 lake --no-cache env bash -ec 'export LEAN_PATH="$(N):$(EXTRA)$$LEAN_PATH"; /usr/bin/time -l lean -s 262144 -M 24000 $(OPTIONS)'
.PHONY: diag
diag:
	mkdir -p $(P)
	CARGO_TARGET_DIR=$(P)/target $(CHARON) cargo --sysroot $(SYS) --preset aeneas --error-on-warnings --dest-file $(P)/authz.llbc -- --locked --offline --lib --target aarch64-apple-darwin --profile dev
	$(AENEAS) -backend lean -lean-bounded -sequential -no-progress-bar -print-error-emitters -dest $(P) $(OPTIONS) $(P)/authz.llbc
	$(MAKE) -s -f config.mk lean OPTIONS="$(P)/Authz.lean"
.PHONY: ch-ui ch
ch-ui:
	cd toolchain/charon/charon && MIRI_SYSROOT=$(SYS) ../bin/charon ui_test tests/ui/const-array-borrow.rs --sysroot $(SYS) $(COPTIONS)
ch:
	cd toolchain/charon/charon && CARGO_HOME=$(D)/tool-home cargo build --locked --offline --release --bin charon --bin charon-driver
	cd toolchain/charon && cp charon/target/release/{charon,charon-driver} bin/
.PHONY: autotest theorem
autotest:
	cd toolchain/aeneas && CHARON_MIRI_SYSROOTS=$(SYS) IN_CI=1 opam exec -- gmake test-$(NAME).rs
MODULE ?= Bounded
theorem:
	mkdir -p $(P)/compiled/$(MODULE)
	cd proof && CI=1 lake --no-cache env bash -c 'export LEAN_PATH="$(P)/compiled:$(EXTRA)$$LEAN_PATH"; cd ../toolchain/aeneas/tests/lean; lean -o "$(P)/compiled/$(MODULE)/$(MODULE).olean" $(MODULE)/$(MODULE).lean && lean -o "$(P)/compiled/$(MODULE)/Properties.olean" $(MODULE)/Properties.lean && lean $(MODULE).lean'

