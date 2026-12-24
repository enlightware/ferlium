# Bindings, Scope, and Mutability

Ferlium lets you name values, limit where those names are visible, and decide which names refer to values that can be modified.
This chapter explains `let` and `let mut`, how scopes work, and the intuitive model behind Ferlium’s mutable value semantics.

## `let` bindings

A `let` [binding](https://en.wikipedia.org/wiki/Name_binding) introduces a new name for a value:

```ferlium
let x = 1;
let y = x + 2;
y
```

Bindings are immutable by default.
That means you can read `x`, but you cannot modify the value of `x` later.

## Raw identifiers

Identifiers start with a Unicode letter or `_`. Later characters may also be Unicode decimal digits; numeric literals themselves use ASCII digits `0`–`9`.

Some words are reserved by the language, such as `type`, `pub`, and `fn`.
When you need to use one of these words as a user-defined name, write it as a raw identifier with `r#`.

```ferlium
let r#type = "message";
r#type
```

The `r#` prefix is only source syntax.
The logical name is still `type`, so raw identifiers are mainly useful for interoperating with external data or APIs whose field names collide with Ferlium keywords.

## `let mut` bindings

Use `let mut` when you want a variable that can be modified after it is defined:

```ferlium
let mut counter = 0;
counter = counter + 1;
counter
```

Assignment itself produces the unit value `()`:

```ferlium
let mut a = 1;
a = 2;   // value is ()
a
```

## Scope

Every block introduces a new [scope](https://en.wikipedia.org/wiki/Scope_(computer_science)).
A name is visible from its definition to the end of the block where it is defined.

```ferlium
let x = 1;
{
    let y = x + 1;
    y
}
```

Here, `y` exists only inside the block.
The block produces the value of its last expression, `3`.

## Assignment order

You can add to a variable with `+=`, as in `counter += 2`.
For both `=` and compound assignments such as `+=`, Ferlium evaluates the right-hand side first.
It then evaluates the left-hand side once.

```ferlium
let mut value = 1;
value += { value = 5; 2 };
value // 7
```

The block sets `value` to `5` and produces `2`.
Only then does `+=` read `value`, so it adds `2` to `5`.

## Shadowing

You can reuse a name in an inner scope.
The new binding temporarily hides the outer one.
This is called shadowing.

```ferlium
let x = 1;
{
    let x = 2;
    x
}
```

The inner `x` does not change the outer `x`.
When the block ends, the outer `x` is visible again.

You can also shadow a name in the same scope:

```ferlium
let x = 1;
let x = x + 1;
x
```

In this case, the first `x` is not accessible after the second `x` is defined.
The type of the new `x` can be different from the old one.
For example, you can shadow an integer with a string:

```ferlium
let x = 1;
let x = f"number {x}";
x
```

Shadowing can be done even though the binding is not mutable, because the new binding is a different name that happens to shadow the old one.

## Function-local variables

Function parameters behave like local bindings and are scoped to the function body. Whether a function can modify a value depends on how that value is passed, which will be discussed later. Function parameters can also be shadowed:

```ferlium
fn add_one(n) {
    let n = n + 1;
    n
}

add_one(10)
```

This uses a new local `n` that shadows the parameter inside the function body.

## Mutable function parameters

You can write `mut` before a function parameter name to get a mutable local binding for it inside the function body:

```ferlium
fn add_one(mut n) {
    n += 1;
    n
}

add_one(10)
```

This is equivalent to writing:

```ferlium
fn add_one(n) {
    let mut n = n;
    n += 1;
    n
}

add_one(10)
```

With `mut n`, the function changes its own local copy of `n`.
The caller’s value stays the same.
You can mix `mut` and non-`mut` parameters freely:

```ferlium
fn add_n(mut x, n) {
    x += n;
    x
}

add_n(5, 3)
```

## Mutable value semantics

When you bind a value to a second name, changing one binding leaves the other unchanged.
This holds even when you update just one part of a value.

```ferlium
let mut p = (1, 2);
let original = p;
p.0 = 3;
(original, p) // ((1, 2), (3, 2))
```

You can update `p.0` because `p` is mutable.
Trying to update `original.0` is a compile-time error.

## Destructuring bindings

`let` can destructure product values instead of binding the whole value to a single name.

### Tuples

Tuple destructuring binds each element by position:

```ferlium
let point = (10, 20);
let (x, y) = point;

(x, y)
```

Use `_` to ignore elements you do not need:

```ferlium
let triple = (1, 2, 3);
let (first, _, third) = triple;

(first, third)
```

Patterns can be nested:

```ferlium
let ((feet, inches), (x, y)) = ((3, 10), (4, 5));

feet + inches + x + y
```

### Records

Anonymous records can be destructured by field name:

```ferlium
let person = { name: "Ada", age: 36 };
let { age, name } = person;

f"{name} is {age}"
```

Field order does not matter.

You can rename fields while destructuring:

```ferlium
let p = { x: 3, y: 4 };
let { x: horizontal, y: vertical } = p;

horizontal + vertical
```

### Named structs

Structs, introduced in [User-Defined Types](./user-defined-types.md), are destructured in the same two ways.
Tuple structs use tuple-style destructuring:

```ferlium
struct Color(int, int, int)

let c = Color(10, 20, 30);
let Color(r, g, b) = c;

r + g + b
```

Record structs use record-style destructuring:

```ferlium
struct Point { x: int, y: int }

let p = Point { x: 3, y: 4 };
let Point { x, y } = p;

x + y
```

For named tuple and record structs, `..` ignores the remaining elements or fields:

```ferlium
struct Point3 { x: int, y: int, z: int }

let p = Point3 { x: 1, y: 2, z: 3 };
let Point3 { x, .. } = p;

x
```

### Mutability in destructuring

Mutability applies to each binding individually:

```ferlium
let (mut a, b) = (1, 2);
a = 10;

a + b
```

This is different from `let mut value = ...`, which makes the whole binding mutable.

## What comes next

The next chapter introduces functions and type inference, showing how Ferlium automatically determines types for your code.
