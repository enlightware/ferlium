# Experimental Features

This chapter describes language features that are available behind the experimental feature gate.
They are useful for trying current designs, writing standard-library code, and exploring patterns that may become part of the stable language later.
Their syntax or exact behavior may still change.

In the command-line REPL and pipe mode, enable them with `--allow-experimental`.
The playground enables them.

## Custom projections

Custom projections let a named type decide how a field-like access such as `.x` is implemented.
This is useful when the public projection should not be the same as the type's stored representation.

For example, `Pixel` stores its coordinates in an array, but exposes `x` and `y` as ordinary projections:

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

After these declarations, `pixel.x` and `pixel.y` can be used like ordinary field access.
The `self` parameter names the value being projected; its type is already given by `Pixel`, so it is not written again.

In these projection bodies, the final expression is the stored place that should be exposed.
That is why reads and assignments through `pixel.x` affect `pixel.coords[0]`.

Define custom projections in the same module as their receiver type.
A custom projection cannot have the name of a stored field of its type.
For types whose representation is private, a custom projection can expose a public field-like view without exposing the stored fields directly.

## Direct subscript access

Custom projections are used through dot syntax.
A subscript can also be used directly with the current receiver-first syntax:

```text
value->[name]
value->[name](arg)
```

This means: use the subscript named `name`, passing `value` as the first argument.
The syntax is provisional, and is useful when experimenting with subscripts outside of dot projection syntax.

A subscript declaration has one shared signature and one or two access bodies.
`ref` is used for reads.
`mut` is used for writes and compound assignment.
If the same body supports both, write `ref mut`:

```ferlium,experimental
subscript first(values: &mut [int]) -> int {
    ref mut {
        values[0]
    }
}

let mut values = [10, 20];
values->[first] += 1;
values->[first]
```

When reads and writes need different implementations, write separate `ref` and `mut` bodies.
As with functions, ordinary subscript parameter and result types may be inferred, and `_` can be used as a placeholder annotation.

A parameter of a subscript can also be passed according to the access, written `&access`.
A read then takes it by value, and a write takes it as `&mut`:

```ferlium,experimental
subscript first(values: &access [int]) -> int {
    ref mut {
        values[0]
    }
}

fn read(values: [int]) -> int {
    values->[first]
}

let mut values = [10, 20];
values->[first] += 1;
read(values)
```

The `self` parameter of a custom projection is passed so.

Array indexing is implemented through the same subscript mechanism, and it composes with custom and named subscripts.

In a chain such as `values->[rows](key)[i]`, Ferlium evaluates the root, then the arguments and indices in order.
It then opens the accesses from left to right, so the code in `rows` (the subscript function) runs after the expression for `i`.
This order applies to reads, writes and mutable arguments.
In an assignment, Ferlium evaluates the right-hand side before any part of the destination.

## Scoped subscripts

Some projections cannot return a place directly.
They need to acquire a resource, expose a temporary place, then release or commit after the access.
Those subscripts use `yield`:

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

The code before `yield` is the prologue.
The code after `yield` is the epilogue.
The caller uses the yielded place between those two parts.

The epilogue runs after the write for an assignment destination and after the call returns for a `&mut` argument.
Several mutable arguments can keep accessors open during the same call if their exclusive accesses are disjoint.
For example, in `swap(a->[cell], b->[cell])`, the epilogue for `b` runs before the epilogue for `a`.
A chain closes its accesses in reverse order once the whole chain has been used.
A later step that takes its receiver by value still runs before earlier steps write back.
To finish a writeback sooner, bind the first part of the chain in a separate `let`.

Scoped members must contain exactly one reachable `yield`, and that `yield` must yield a place.
That place must belong to a local that the member owns and that lives until the end of the member.
In a `ref` member, `let local = slot; yield local` yields the value that `slot` had at the `let`.
A `mut` member must yield a mutable place.
In `cell`, the caller updates `local`. The epilogue copies its new value back to `slot`.
For now, the `yield` path must be block-structured: the `yield` may be nested in blocks, but not inside conditionals, matches, or loops.

Only a `mut` member can have an epilogue.
A member used for reading, `ref` or `ref mut`, must finish when it yields its place: nothing may follow its `yield`.
Reading through a subscript then behaves like reading a variable: `f(value->[s])` behaves as `let v = value->[s]; f(v)`.
Such a member can still compute a temporary before the `yield` and yield it.
A subscript that is read and that writes back has two members, here as a custom projection:

```ferlium,experimental
struct Celsius { kelvin: float }

subscript Celsius.degrees(self) -> float {
    ref {
        let degrees = self.kelvin - 273.15;
        yield degrees
    }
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

What must happen after a read, for example recording it, is written as a call after the read.

## First-class subscripts

Subscripts can be stored in variables and passed around as values.
The receiving code can then decide which place to access:

```ferlium,experimental
subscript first(values: &mut [int]) -> int {
    ref mut {
        values[0]
    }
}

subscript second(values: &mut [int]) -> int {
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
subscript first(values: &mut [int]) -> int {
    ref mut {
        values[0]
    }
}

struct Lens {
    slot: subscript(&mut [int]) -> int ref mut ! fallible,
}

fn get(values: &mut [int], slot: subscript(&mut [int]) -> int ref) -> int {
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

A parameter passed according to the access is written `&access` in a subscript type too, as `subscript(&access [int]) -> int ref mut`.

If nothing in the function says more about the type of a subscript parameter, its receiver is taken as `&access`, and every other argument by value.
Write the type when the subscript asks for something else: `get` needs it, because this `first` takes its receiver as `&mut` even to read.

Each member can be followed by its effects, as a function type can: `ref ! (fallible) mut ! (read, write)` gives each member its own, and `ref mut ! fallible` gives the same to both.
Effects that are not written are inferred in annotations, and absent in type definitions, as for function types.

If the place itself holds a function or a subscript, put its type in parentheses: `subscript(&mut [int]) -> ((int) -> int) ref`.
Without them, `ref` would look like it belongs to the inner type.

The same goes for the effects of the members.
In the return type of a function or in a type argument, an effect written last belongs to the enclosing function or type, so wrap the whole subscript type in parentheses to keep it: `fn pick() -> (subscript(&mut [int]) -> int ref mut ! fallible)`.
