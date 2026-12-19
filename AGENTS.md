# AGENTS.md

## Project Context

Ferlium is a functional embedded language with generics and static typing.
It aims at bringing the convenience of writing of Python, the safety of Rust, and the expressiveness of Haskell.
It achieves so by borrowing the type system from Haskell, the syntax from Rust, and a simple mutable value semantics.

## Preferred Commands
- Run all native tests efficiently: `cargo nextest run`
- Also run test subsets with `nextest`: `cargo nextest run <substring>`
- Run language tests under Wasm in Node: `make test-wasm-release`
- Run the linters: `make lint`
- Validate IDE Lezer grammar: `make validate-grammar` in `playground/`
- Format the code: `cargo fmt`
- Print content of std: `cargo run --example ferlium -- --print-std`
- Compile and run an expression: `echo "1 + 1" | cargo run --example ferlium` where `1 + 1 ` is your expression.
- Measure optimizations: `make bench-wasm-callgrind ARGS="--optimized-only --no-mir <workloads>"` (diffs against the previous run: run the base first). Interpreter speed (`make bench`) is not a goal.

## Workflow Rules
- Follow the surrounding code's style; prefer Rust `use` imports over fully qualified paths.
- When you need indices, if relevant use typed ids as defined in `src/module/id.rs`.
- Prefix particularly slow test functions with `slow_` so nextest starts them early.
- **IF** you modify compiler behaviour, optimizations, runtime behaviour, or language tests, **THEN** run the relevant native tests and `make test-wasm-release`; native tests alone do not exercise the Wasm backend.
- **IF** you modify the main parser file `src/parser.lalrpop`, **THEN** you must also update the IDE Lezer grammar file `playground/src/language/language.grammar` and validate it.
- **IF** we agree to remove a feature, **THEN** you must **NOT** add a unit test to make sure that this feature is removed.
- **IF** you modify compiler behaviour or language features, **THEN** update the documentation in `doc/` if necessary.
