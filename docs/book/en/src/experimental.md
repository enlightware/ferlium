# Experimental Features

This chapter describes language features that are available behind the experimental feature gate.
They are useful for trying current designs, writing standard-library code, and exploring patterns that may become part of the stable language later.
Their syntax or exact behavior may still change.

In the command-line REPL and pipe mode, enable them with `--allow-experimental`.
The playground enables them.

## Custom projections

A custom projection lets you use field syntax to read or update part of a value.
For example, `Pixel` stores its coordinates in an array and exposes them as `pixel.x` and `pixel.y`.

Use `subscript` to define each projection.
The `ref` body handles reads and the `mut` body handles writes.
When reads and writes use the same code, you can combine them in a single `ref mut` body.

```ferlium,experimental
struct Pixel {
    coords: [int],
}

subscript Pixel.x(self) -> int {
    ref mut {
        self.coords[0]
    }
}

subscript Pixel.y(self) -> int {
    ref mut {
        self.coords[1]
    }
}

let mut pixel = Pixel { coords: [5, 12] };
pixel.x += 1;

(pixel.x, pixel.y)
```

`self` is the pixel being accessed.
The last expression in each body identifies a **place**, a location where a value is stored.
Here `pixel.x += 1` updates `pixel.coords[0]`, so the example produces `(6, 12)`.

Define a custom projection in the same module as the type it belongs to.
A custom projection cannot have the name of a stored field of its type.
For types whose representation is private, a custom projection can expose a public field-like view without exposing the stored fields directly.

## Direct subscript access

You can also name a subscript directly.
The value before `->` is its first argument, called the **receiver**.

```text
value->[name]
value->[name](arg)
```

For example, `values->[first]` gives access to the first element of `values`.

```ferlium,experimental
subscript first(values: &access [int]) -> int {
    ref mut {
        values[0]
    }
}

let mut values = [10, 20];
values->[first] += 1;
values->[first]
```

With `&access`, a read takes the array by value and a write takes it by mutable reference.
Using `&mut` instead would require a mutable array even for reads.
The `self` parameter of a custom projection works like `&access`.

As with functions, Ferlium can infer subscript parameter and result types.
You can use `_` as a placeholder.

### Access order

Array indexing is itself a subscript.
In `values->[rows](key)[i]`, both `key` and `i` are subscript arguments.
Ferlium first identifies the receiver `values`, then evaluates `key` and `i` in that order.
Only then does it run the code in `rows` and index the result.

This order applies to reads, writes and mutable arguments.
In an assignment, the [right-hand side comes first](./scope-and-mutability.md#assignment-order), before any part of the destination.

## Scoped subscripts

Use `yield` when a subscript needs to pause while the caller reads or updates a value.
For example, `cell` lets the caller update a local copy and then writes it back.

```ferlium,experimental
subscript cell(slot: &mut int) -> int {
    mut {
        let mut local = slot;
        yield local;
        slot = local
    }
}

let mut value = 1;
value->[cell] += 2;
value
```

At `yield local`, `cell` pauses.
The caller adds `2` to `local`, then `cell` resumes and writes `3` back to `slot`.
The code that runs when the subscript resumes is called the **epilogue**.

A scoped body must have exactly one reachable `yield`.
It can be nested in blocks, but not in a conditional, a match or a loop.

### Reading and writing

A `ref` body yields a value, which can be the result of a calculation.
A `mut` body yields a place the caller can update.
For example, this projection lets you read and set a temperature in degrees Celsius while storing it in kelvin.

```ferlium,experimental
struct Celsius { kelvin: float }

subscript Celsius.degrees(self) -> float {
    ref { yield self.kelvin - 273.15 }
    mut {
        let mut degrees = self.kelvin - 273.15;
        yield degrees;
        self.kelvin = degrees + 273.15
    }
}

let mut t = Celsius { kelvin: 300.0 };
t.degrees = 20.0;
t.degrees
```

For a read, `yield` must be the last operation.
Here the `ref` body yields the temperature in degrees Celsius and stops.
If you need to record the read, make an explicit call afterwards.

For a write, `yield` must give the caller a mutable place.
The caller sets the local variable `degrees` to `20.0`.
The epilogue converts that temperature back to kelvin.

The mutable place can be a local variable, the first parameter if passed as `&mut`, or part of either.
For now, `yield value->[cell]` is rejected for writes because `cell` itself yields.

A shared `ref mut` body must satisfy both rules.
If a write needs an epilogue, as in this example, use a separate `mut` body.

### When writes finish

For an assignment, the epilogue runs after the write.
For a mutable argument, it runs when the call ends.
Several disjoint mutable arguments can keep subscripts open during the same call.
If `swap` takes two mutable arguments, `swap(a->[cell], b->[cell])` runs the epilogue for `b` before the one for `a`.

A chain also closes in reverse order.
Even a step that takes its receiver by value runs before earlier steps write back.
If the next step only needs a value, you can split the chain with a `let` to finish the first step sooner.

## First-class subscripts

Subscripts can be stored in variables and passed around as values.
The receiving code can then decide which place to access:

```ferlium,experimental
subscript first(values: &access [int]) -> int {
    ref mut {
        values[0]
    }
}

subscript second(values: &access [int]) -> int {
    ref mut {
        values[1]
    }
}

fn bump_chosen(values: &mut [int], left, right, use_left) {
    if use_left {
        values->[left] += 1
    } else {
        values->[right] += 1
    }
}

let mut values = [5, 12];
bump_chosen(values, first, second, false);
values
```

Here, `bump_chosen` receives two subscripts and chooses which one to use.
The compiler infers the types of `left` and `right` from the way they are used.
The subscript value is still distinct from a function value: it describes place access, not an ordinary call that returns a value.

### Subscript types

The type of a subscript is written like its declaration, without the names and the bodies: the keyword `subscript`, the parameter types, the type of the place, then the members.
The members are `ref`, `mut`, or `ref mut` for both:

```ferlium,experimental
subscript first(values: &access [int]) -> int {
    ref mut {
        values[0]
    }
}

struct Lens {
    slot: subscript(&access [int]) -> int ref mut ! fallible,
}

fn get(values: [int], slot: subscript(&access [int]) -> int ref) -> int {
    values->[slot]
}

fn bump(values: &mut [int], lens: Lens) {
    let slot = lens.slot;
    values->[slot] += 1
}

let mut values = [5, 12];
bump(values, Lens { slot: first });
get(values, first)
```

A subscript type asks for the members it lists, and a subscript with more members is accepted: `get` only reads through `slot`, and takes `first`, which can also write.
Writing through `slot` in `get` would be rejected, as its type has no `mut` member.

When inferring a subscript parameter’s type, Ferlium defaults to `&access` for the receiver and passes the other arguments by value.
Write the type explicitly if the subscript needs different access.

Each member can be followed by its effects, as a function type can: `ref ! (fallible) mut ! (read, write)` gives each member its own, and `ref mut ! fallible` gives the same to both.
Effects that are not written are inferred in annotations, and absent in type definitions, as for function types.

If the place itself holds a function or a subscript, put its type in parentheses: `subscript(&access [int]) -> ((int) -> int) ref`.
Without them, `ref` would look like it belongs to the inner type.

The same goes for the effects of the members.
In the return type of a function or in a type argument, an effect written last belongs to the enclosing function or type, so wrap the whole subscript type in parentheses to keep it: `fn pick() -> (subscript(&access [int]) -> int ref mut ! fallible)`.
