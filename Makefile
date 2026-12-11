# Fuzzing duration in seconds
FUZZ_TIME ?= 30
# Per-input libFuzzer timeout in seconds.
FUZZ_ITEM_TIMEOUT ?= 60
# Number of parallel libFuzzer workers. Defaults to the online CPU count on Linux.
# Each worker may use up to FUZZ_RSS_LIMIT_MB of memory, so lower this on machines with less RAM.
FUZZ_JOBS ?= $(shell nproc 2>/dev/null || getconf _NPROCESSORS_ONLN 2>/dev/null || echo 1)
# Per-worker memory limit in MB. Building std from source under AddressSanitizer,
# when the std cache is missing, takes about 2 GB, so libFuzzer's 2048 MB default is too low.
FUZZ_RSS_LIMIT_MB ?= 4096
# Directory where libFuzzer writes fuzz-*.log files in multi-worker mode.
FUZZ_LOG_DIR ?= fuzz/logs
# libFuzzer links the C++ standard library through clang. On systems where clang
# does not know GCC's library directory, expose it through LIBRARY_PATH.
CXX_STDLIB_PATH ?= $(shell c++ -print-file-name=libstdc++.so 2>/dev/null)
CXX_STDLIB_DIR ?= $(if $(filter /%,$(CXX_STDLIB_PATH)),$(dir $(CXX_STDLIB_PATH)))
FUZZ_ENV := ASAN_OPTIONS=detect_leaks=0
# Without this, libFuzzer reruns inputs for a leak check that ASAN_OPTIONS has turned off.
FUZZ_NO_LEAK_CHECK := -detect_leaks=0
# Leak detection costs roughly 3x throughput, so it is opt-in rather than on by default.
FUZZ_ENV_LEAKS := ASAN_OPTIONS=detect_leaks=1
ifneq ($(strip $(CXX_STDLIB_DIR)),)
FUZZ_ENV += LIBRARY_PATH=$(CXX_STDLIB_DIR):$${LIBRARY_PATH}
FUZZ_ENV_LEAKS += LIBRARY_PATH=$(CXX_STDLIB_DIR):$${LIBRARY_PATH}
endif
FUZZ_DIRS = --fuzz-dir $(CURDIR)/fuzz --target-dir $(CURDIR)/target
FUZZ_RUN_LIMITS = -max_total_time=$(FUZZ_TIME) -timeout=$(FUZZ_ITEM_TIMEOUT) -rss_limit_mb=$(FUZZ_RSS_LIMIT_MB) -jobs=$(FUZZ_JOBS) -workers=$(FUZZ_JOBS)
# The effect targets decode generator inputs: longer inputs add nothing.
FUZZ_GENERATOR_FLAGS = -max_len=512 -len_control=0
GRAMMAR_SEEDS = $(CURDIR)/fuzz/corpus/grammar_ide_compile

# $(call fuzz_run,environment,target,seed corpora,libFuzzer flags)
# Runs a target from its generated corpus, which libFuzzer writes to, then the seed corpora.
define fuzz_run
	mkdir -p fuzz/corpus-generated/$(2) $(FUZZ_LOG_DIR)/$(2)
	cd $(FUZZ_LOG_DIR)/$(2) && $(1) cargo +nightly fuzz run $(FUZZ_DIRS) $(2) $(CURDIR)/fuzz/corpus-generated/$(2) $(3) -- $(4) $(FUZZ_RUN_LIMITS)
endef

# $(call fuzz_cmin,target)
define fuzz_cmin
	mkdir -p fuzz/corpus-generated/$(1)
	$(FUZZ_ENV) cargo +nightly fuzz cmin $(FUZZ_DIRS) $(1) $(CURDIR)/fuzz/corpus-generated/$(1) -- $(FUZZ_NO_LEAK_CHECK) -timeout=$(FUZZ_ITEM_TIMEOUT) -rss_limit_mb=$(FUZZ_RSS_LIMIT_MB)
endef

# Number of callgrind benchmarks to run in parallel: physical cores, not logical threads.
#
# Parallelism is sound here in a way it is not for wall-clock benchmarking. Callgrind counts the
# instructions of the *simulated* program and simulates the cache with fixed parameters, so neither
# metric can be perturbed by what else runs on the machine.
#
# Physical cores rather than `nproc` because a callgrind worker is a serial, CPU-bound simulator
# with a large shadow-memory working set: two of them on one physical core contend for the same L1
# and L2 and the same execution ports, so an SMT sibling buys much less than a core does.
BENCH_JOBS ?= $(shell c=$$(lscpu -p=Core,Socket 2>/dev/null | grep -v '^\#' | sort -u | wc -l); \
	if [ "$$c" -gt 0 ] 2>/dev/null; then echo $$c; \
	else nproc 2>/dev/null || getconf _NPROCESSORS_ONLN 2>/dev/null || echo 1; fi)

# Valgrind 3.18's Rust v0 demangler is broken, so Gungraun's Rust-symbol entry points silently
# collect zero events. An uninstalled Valgrind build can be selected with VALGRIND=/path/vg-in-place.
VALGRIND ?= valgrind
# Directory holding valgrind.h and callgrind.h; derived from VALGRIND when left empty.
VALGRIND_INCLUDE ?=
VALGRIND_MIN_VERSION := 3.19.0

install-deps:
	cargo install cargo-nextest --locked
	cargo install --version 0.19.4 gungraun-runner

lint:
	cargo clippy -- -D warnings

test-local:
	RUST_LOG=ferlium=debug cargo nextest run --no-fail-fast

test-native-abi:
	cargo nextest run --test native_abi
	python3 tests/native_abi/check_wasm.py

include wasm-tests/browser.mk

test-wasm:
	$(WASM_BROWSER_TEST_PROFILE) $(WASM_BROWSER_TEST_ENV) wasm-pack test --chrome --firefox --headless --test language --lib --features wasm-text
	cd playground/script-api && $(WASM_BROWSER_TEST_PROFILE) $(WASM_BROWSER_TEST_ENV) wasm-pack test --chrome --firefox --headless --lib

test-wasm-linkage:
	CARGO_PROFILE_TEST_DEBUG=0 $(WASM_BROWSER_TEST_ENV) wasm-pack test --release --chrome --firefox --headless --lib -- wasm_linkage
	CARGO_PROFILE_TEST_DEBUG=0 wasm-pack test --release --node --lib -- wasm_linkage

test-wasm-codegen:
	CARGO_PROFILE_TEST_DEBUG=0 $(WASM_BROWSER_TEST_ENV) wasm-pack test --release --chrome --firefox --headless --lib -- wasm_codegen
	CARGO_PROFILE_TEST_DEBUG=0 wasm-pack test --release --node --lib -- wasm_codegen

test-wasm-release:
	CARGO_PROFILE_TEST_DEBUG=0 wasm-pack test --release --node --test language

test: test-local test-wasm test-wasm-repl

test-miri:
	# Focus on provenance and ownership; native fixtures avoid compiling std under Miri.
	cargo +nightly miri test --lib -- \
		hir::value::tests::discard_storage_recursively_reclaims_runtime_payloads \
		hir::native_functions::tests::native_adapter_borrows_disjoint_places_during_failure \
		hir::native_functions::tests::native_failure_preserves_output_ownership_and_reuses_state \
		hir::native_functions::tests::native_drop_consumes_the_slot_before_storage_reclamation

check-valgrind:
	@version=$$("$(VALGRIND)" --version 2>/dev/null | sed -n 's/^valgrind-\([0-9][0-9.]*\).*$$/\1/p'); \
	if [ -z "$$version" ]; then \
		echo "Could not run Valgrind at $(VALGRIND)" >&2; exit 1; \
	fi; \
	oldest=$$(printf '%s\n%s\n' "$(VALGRIND_MIN_VERSION)" "$$version" | sort -V | head -n1); \
	if [ "$$oldest" != "$(VALGRIND_MIN_VERSION)" ]; then \
		echo "Valgrind $$version is too old; Ferlium benchmarks require >= $(VALGRIND_MIN_VERSION) for Rust v0 symbol matching" >&2; exit 1; \
	fi

bench: check-valgrind
	GUNGRAUN_VALGRIND_BIN="$(VALGRIND)" GUNGRAUN_PARALLEL=$(BENCH_JOBS) cargo bench

bench-wasm:
	wasm-pack build examples/wasm-profile --target nodejs --release --out-dir ../../target/wasm-profile
	node examples/wasm-profile/run.mjs $(ARGS)

bench-wasm-callgrind: check-valgrind
	wasm-pack build examples/wasm-profile --target nodejs --release --out-dir ../../target/wasm-profile
	VALGRIND="$(VALGRIND)" VALGRIND_INCLUDE="$(VALGRIND_INCLUDE)" BENCH_JOBS=$(BENCH_JOBS) node examples/wasm-profile/callgrind.mjs $(ARGS)

fuzz-ide:
	$(call fuzz_run,$(FUZZ_ENV),ide_compile_any,$(CURDIR)/fuzz/corpus/programs $(CURDIR)/fuzz/corpus/diagnostics $(CURDIR)/fuzz/corpus/parse_any,$(FUZZ_NO_LEAK_CHECK))

fuzz-grammar:
	$(call fuzz_run,$(FUZZ_ENV),grammar_ide_compile,$(GRAMMAR_SEEDS),$(FUZZ_NO_LEAK_CHECK))

fuzz-optimization:
	$(call fuzz_run,$(FUZZ_ENV),grammar_optimization_differential,$(GRAMMAR_SEEDS),$(FUZZ_NO_LEAK_CHECK))

fuzz-effect-soundness:
	$(call fuzz_run,$(FUZZ_ENV),effect_soundness,,$(FUZZ_NO_LEAK_CHECK) $(FUZZ_GENERATOR_FLAGS))

fuzz-effect-selection:
	$(call fuzz_run,$(FUZZ_ENV),effect_selection,,$(FUZZ_NO_LEAK_CHECK) $(FUZZ_GENERATOR_FLAGS))

fuzz-deep-types:
	$(call fuzz_run,$(FUZZ_ENV),deep_types,,$(FUZZ_NO_LEAK_CHECK) $(FUZZ_GENERATOR_FLAGS))

fuzz-argument-modes:
	$(call fuzz_run,$(FUZZ_ENV),argument_modes,,$(FUZZ_NO_LEAK_CHECK) $(FUZZ_GENERATOR_FLAGS))

fuzz-contract-forms:
	$(call fuzz_run,$(FUZZ_ENV),contract_forms,,$(FUZZ_NO_LEAK_CHECK) $(FUZZ_GENERATOR_FLAGS))

fuzz-optimization-leaks:
	$(call fuzz_run,$(FUZZ_ENV_LEAKS),grammar_optimization_differential,$(GRAMMAR_SEEDS),)

# `fuzz-argument-modes` and `fuzz-contract-forms` are run on their own, as they still find known
# open bugs.
fuzz: fuzz-ide fuzz-grammar fuzz-optimization fuzz-effect-soundness fuzz-effect-selection fuzz-deep-types

fuzz-cmin-ide:
	$(call fuzz_cmin,ide_compile_any)

fuzz-cmin-grammar:
	$(call fuzz_cmin,grammar_ide_compile)

fuzz-cmin-optimization:
	$(call fuzz_cmin,grammar_optimization_differential)

fuzz-cmin-effect-soundness:
	$(call fuzz_cmin,effect_soundness)

fuzz-cmin-effect-selection:
	$(call fuzz_cmin,effect_selection)

fuzz-cmin-deep-types:
	$(call fuzz_cmin,deep_types)

fuzz-cmin-argument-modes:
	$(call fuzz_cmin,argument_modes)

fuzz-cmin-contract-forms:
	$(call fuzz_cmin,contract_forms)

fuzz-cmin: fuzz-cmin-ide fuzz-cmin-grammar fuzz-cmin-optimization fuzz-cmin-effect-soundness fuzz-cmin-effect-selection fuzz-cmin-deep-types fuzz-cmin-argument-modes fuzz-cmin-contract-forms

repl-hir:
	RUST_BACKTRACE=1 cargo run --example ferlium -- --hir $(ARGS)

repl-mir:
	RUST_BACKTRACE=1 cargo run --example ferlium -- $(ARGS)

build-wasm-repl:
	wasm-pack build examples/wasm-repl --target nodejs --release --out-dir ../../target/wasm-repl

repl-wasm: build-wasm-repl
	node examples/wasm-repl/run.mjs $(ARGS)

test-wasm-repl: build-wasm-repl
	node --test examples/wasm-repl/repl.test.mjs

profile-mir:
	cargo run --release --example mir_profile -- $(WORKLOADS)

profile-physical-mir:
	cargo run --release --example mir_profile -- --physical $(WORKLOADS)

profile-compile: check-valgrind
	@test -n "$(WORKLOAD)" || { echo "usage: make profile-compile WORKLOAD=name [REPEATS=n]" >&2; exit 1; }
	CARGO_PROFILE_RELEASE_DEBUG=true cargo build --release --example compile_profile
	mkdir -p target/compile-profile
	"$(VALGRIND)" --tool=callgrind --toggle-collect='*compile_profile::measured*' --callgrind-out-file=target/compile-profile/callgrind.$(WORKLOAD).out target/release/examples/compile_profile $(WORKLOAD) $(REPEATS)

print-std:
	cargo run --example ferlium -- --print-std

book-devel:
	cargo install mdbook
	mdbook serve --open docs/book/en

validate-book:
	cargo run --example validate_book docs/book/en/

update-license-headers:
	git ls-files --cached --others --exclude-standard -z -- '*.rs' '*.ts' | xargs -0 -r licensure --in-place


.PHONY: install-deps
.PHONY: lint
.PHONY: test-local
.PHONY: test-native-abi
.PHONY: test-wasm
.PHONY: test-wasm-linkage
.PHONY: test-wasm-codegen
.PHONY: test-wasm-release
.PHONY: test
.PHONY: test-miri
.PHONY: check-valgrind
.PHONY: bench
.PHONY: bench-wasm
.PHONY: bench-wasm-callgrind
.PHONY: fuzz-ide
.PHONY: fuzz-grammar
.PHONY: fuzz-optimization
.PHONY: fuzz-optimization-leaks
.PHONY: fuzz-effect-soundness
.PHONY: fuzz-effect-selection
.PHONY: fuzz-deep-types
.PHONY: fuzz-argument-modes
.PHONY: fuzz-contract-forms
.PHONY: fuzz
.PHONY: fuzz-cmin-ide
.PHONY: fuzz-cmin-grammar
.PHONY: fuzz-cmin-effect-soundness
.PHONY: fuzz-cmin-effect-selection
.PHONY: fuzz-cmin-deep-types
.PHONY: fuzz-cmin-argument-modes
.PHONY: fuzz-cmin-contract-forms
.PHONY: fuzz-cmin-optimization
.PHONY: fuzz-cmin
.PHONY: repl-hir
.PHONY: repl-mir
.PHONY: build-wasm-repl
.PHONY: repl-wasm
.PHONY: test-wasm-repl
.PHONY: profile-mir
.PHONY: profile-physical-mir
.PHONY: profile-compile
.PHONY: print-std
.PHONY: book-devel
.PHONY: validate-book
.PHONY: update-license-headers
