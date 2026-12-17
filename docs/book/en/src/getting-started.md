# Getting Started

In this chapter you will run Ferlium code for the first time, evaluate a few expressions, and see how the different execution methods report results and errors.

## Run Ferlium

You can interact with Ferlium in three common ways:

- **Online playground**: visit the [Ferlium playground](https://enlightware.github.io/ferlium/playground/) and type code in the editor; results appear on the bottom.
- **REPL**: start the native interactive prompt with `cargo run --example ferlium`, or use `make repl-wasm` to execute generated Wasm in Node, as in the playground. Type expressions and see their results.
- **Local execution**: put code in a file and run it locally with `cat FILENAME | cargo run --example ferlium` (Unix shell).

This chapter focuses on what to type once you are able to run Ferlium code using one of these methods.

When Ferlium is embedded in a host, this host can provide functions beyond the standard library.
For example, the REPL and piped scripts provide `print` to display text.

## Your first expression

Enter a simple expression and observe its value.

```ferlium
1 + 2
```

Result: `3`

## A small script

A multi-line script can build a value step by step. The last expression is the result of the script.

```ferlium
let mut total = 0;
total = total + 1;
total = total + 2;
total
```

Result: `3`

## A simple function

Define a function and call it.
Each REPL submission is a separate module.
To reuse `double` in later submissions, write `pub fn double` instead of `fn double` below.

```ferlium
fn double(x) { x * 2 }

double(21)
```

Result: `42`

You can also pass a floating-point number to the same function.

```ferlium
# fn double(x) { x * 2 }
double(1.5)
```

Result: `3.0`

## Seeing results

A script containing only definitions has no result to display.
Add a final expression such as `double(21)` to see a result.

In the playground and the REPL, the value of the last expression is shown immediately.
When running a local script, the value of the last expression in the file is the result produced by the script.

## A first error

If the types do not line up, Ferlium reports a compile-time error and points to the relevant spans. For example:

```ferlium,compile_fail
let x: int = true;
x
```

You will see a type-mismatch error stating that the `true` value has type `bool`, which does not match the `int` annotation, along with location information for both parts of the code.

## Reading this book

If you read this book through its Markdown sources, lines starting with `# ` contain setup code hidden in the rendered book.
If you copy an example from the Markdown, remove the prefix and keep the code.

## What comes next

Continue with the next chapter on the core language to build on these basics.
