# Trait Implementations and Coherence

Ferlium lets user code implement both standard-library traits and user-defined traits.
This chapter covers the surface syntax for `impl`, generic impls, explicit trait bindings, and the rules that keep trait resolution unambiguous.

## Basic impl syntax

For a simple single-input trait with no explicit output types, the syntax is:

```ferlium
struct Counter(int)

impl SizedSeq for Counter {
    fn len(counter: Counter) {
        counter.0
    }
}
```

This is the compact form of an impl header.
It works well for traits that conceptually operate on one main type.
You can think of it as sugar for an explicit binding such as `impl SizedSeq for <Self = Counter> { ... }`.

## Default methods

A trait method can provide a body. Implementations may omit that method to use the default, or supply their own body to override it:

```ferlium
trait Measure<Self> {
    fn measure(value: Self) -> int;
    fn doubled(value: Self) -> int { measure(value) * 2 }
}

impl Measure for int {
    fn measure(value: int) -> int { value }
}

doubled(21) // 42
```

Default bodies are checked once, where the trait is declared, even if there are no implementations.
A default must work for every type and effect parameter in its signature, using the trait's own methods and its declared parent and `where` constraints.
It cannot silently add requirements on implementations.
Names in a default resolve in the trait's module, including private helpers.

Both default bodies and written impl methods can call sibling methods.
Such calls use the same implementation, including its overrides.
This also works in generic impls and in impls whose types are inferred without a `for` header.

For example, `Ord` provides `lt`, `le`, `gt` and `ge` with defaults based on `cmp`.
The operators `<`, `<=`, `>` and `>=` call those methods, including any overrides.
An override should agree with `cmp`; the compiler does not check that agreement.

`Value` provides `ne` with the default `not eq(left, right)`. The `!=` operator calls
this method, including any override. Native and automatically derived implementations inherit
the default too. An override should remain the complement of `eq`; the compiler does not check this law.

Associated constants do not have defaults.

## Generic impls

Impls can introduce their own generic parameters with Rust-like binder syntax:

```ferlium
struct Bag<T>([T])

impl<T> SizedSeq for Bag<T> {
    fn len(bag: Bag<T>) {
        len(bag.0)
    }
}
```

Here the impl says: for every `T`, `Bag<T>` is a sized sequence.
An impl's methods must work for every choice of generic parameters satisfying its requirements.
They cannot silently specialize a parameter to one concrete type or require two independent parameters to be equal.
The same binder syntax also works for more involved generic impls, including iterator-like types.
The next sections show those richer impl headers.

Functions and impls can use any impl of their module, whether it is declared before or after them.
A generic impl and a generic helper can call each other when the helper can carry the trait requirement without needing more type or effect information from the impl.
If each needs information that can only be inferred from the other, the compiler reports an inference limitation.
Moving the helper's body into the impl method can resolve this.
If only a concrete implementation is needed, another option is a header specifying all input and output types and effects, with no generic parameters, such as `impl SizedSeq for Bag<int>`.

## Impl-level `where` clauses

Impls may also carry their own `where` clause.
This is useful when an implementation only applies under extra trait assumptions:

```ferlium
struct Wrapper<T>(T)

impl<T> SizedSeq for Wrapper<T>
where
    T: SizedSeq
{
    fn len(wrapper: Wrapper<T>) {
        len(wrapper.0)
    }
}
```

Here, `Wrapper<T>` is a sized sequence whenever its inner value is.
The extra constraints become part of the impl itself.
They participate in trait selection and in coherence checking, just like the types named in the impl header.
As for functions, the clause is complete: the impl solves any other requirement of its methods itself.

## Explicit bindings

Some traits relate more than one input type, or also expose output slots.
In those cases, an impl header can spell the bindings explicitly.

### Multi-input traits

For multi-parameter traits such as `Cast`, named bindings are usually the clearest choice:

```ferlium
struct Wrapper<T>(T)

impl<T> Cast for <From = T, To = Wrapper<T>> {
    fn cast(value: T) -> Wrapper<T> {
        Wrapper(value)
    }
}
```

Ferlium also accepts positional input bindings such as `impl<T> Cast for <Wrapper<T>, T> { ... }`.
Named bindings are usually easier to read, and they line up naturally with traits that also have output slots.

### Traits with output types and effects

Traits such as `Iterator` have output slots.
You may write them explicitly:

```ferlium
struct TransformIter<I, T, O ! MapperEffect>
where
    I: Iterator<Item = T ! NextEffect = ()>
{
    iterator: I,
    mapper: (T) -> O ! MapperEffect,
}

impl<I, T, O ! MapperEffect> Iterator for <Self = TransformIter<I, T, O ! MapperEffect> |-> Item = O ! NextEffect = MapperEffect> {
    // `&mut`: `next` may modify the iterator in place.
    fn next(it: &mut TransformIter<I, T, O ! MapperEffect>) -> Option<O> {
        match next(it.iterator) {
            Some(value) => Some(it.mapper(value)),
            None => None,
        }
    }
}
```

Writing output bindings is optional.
If you omit them, Ferlium infers them from the method signatures.
If you write them explicitly, they must agree with the inferred ones.
Effect outputs, such as `NextEffect`, work the same way for traits that expose them.

An explicit effect output is a bound that callers rely on, and an implementation method must accept every argument the trait method allows.
The chapter on [effects](./effects.md#effects-in-traits) explains how these bounds apply to effects.

## Associated constants

Traits may also declare associated constants.
An associated constant is a named literal value selected through trait resolution:

```ferlium
trait HasConst<Self> {
    const C: Self;
}

impl HasConst for int {
    const C = 7;
}
```

Associated constants are accessed through the trait name:

```ferlium
# trait HasConst<Self> {
#     const C: Self;
# }
# impl HasConst for int {
#     const C = 7;
# }
HasConst::C
```

If the trait has an inferred input type, Ferlium infers it from context.
You can also spell it explicitly:

```ferlium
# trait HasConst<Self> {
#     const C: Self;
# }
# impl HasConst for int {
#     const C = 7;
# }
HasConst::<int>::C
```

The `::` before the explicit type arguments keeps this syntax unambiguous with the `<` comparison operator.

## Coherence

Ferlium uses a strict coherence rule for trait implementations:

- for any given trait application, there must be at most one applicable impl
- overlapping impls are rejected

This keeps trait resolution predictable.
The compiler never has to choose arbitrarily between two equally valid impls.

For example, this is rejected because both impls target the same trait and type:

```ferlium,compile_fail
struct Wrapper(int)

impl Serialize for Wrapper {
    fn serialize(value: Wrapper) {
        None
    }
}

impl Serialize for Wrapper {
    fn serialize(value: Wrapper) {
        None
    }
}
```

The same rule also rejects overlapping generic impls.
For example, if two generic impl declarations could both apply to the same types, Ferlium rejects them.

Impls that differ only in their output types still overlap.

So do impls that differ only in `where` constraints on a type parameter, because another module could define a type that meets both constraints:

```ferlium,compile_fail
trait Small<Self> {}
trait Large<Self> {}
trait Describe<Self> {}

struct Wrapper<T>(T)

impl<T> Describe for Wrapper<T> where T: Small {}
impl<T> Describe for Wrapper<T> where T: Large {}
```

## The orphan rule

Ferlium does not let an arbitrary module implement an existing foreign trait for arbitrary foreign input types.
When you implement a trait of another module, the impl needs a local named type among its inputs, with no bare type parameter before it, in the order the trait declares its inputs.
That first local input owns the impl.

This restriction is called the orphan rule.
More generally:

- a local trait requires no local input type
- a foreign trait requires a local named input type, with no bare type parameter before it

For traits with several inputs, the order matters.
`Cast` declares the target type first, so a module can convert anything into its own types, as in `impl<T> Cast for <To = Wrapper<T>, From = T>`.
Converting its own type into anything, `impl<T> Cast for <To = T, From = Wrapper<T>>`, is rejected, because another module could own the same conversion through its own target type.
To accept any input, wrap it in a local type.

This is allowed, because `Counter` is local to the current module:

```ferlium
struct Counter(int)

impl SizedSeq for Counter {
    fn len(counter: Counter) {
        counter.0
    }
}
```

This is rejected, because both the trait and the input type are foreign:

```ferlium,compile_fail
impl SizedSeq for int {
    fn len(value: int) {
        1
    }
}
```

The orphan rule gives each trait application a single module that may implement it, so modules that do not know each other never provide competing impls.

## Structural types

Ferlium currently disallows direct implementations on tuples, records, structural variants, and function types, even for local traits.
This restriction also applies to aliases of these types, such as `Option<T>`.

## Sealed traits

A trait marked `#[sealed]` can only be implemented in its own module.
Other modules can still use it, but cannot implement it, even for their own types:

```ferlium
#[sealed]
pub trait Polygon<Self> {
    fn sides(polygon: Self) -> int;
}

pub struct Square;

impl Polygon for Square {
    fn sides(square: Square) -> int {
        4
    }
}

sides(Square)
```

This keeps the implementations of a trait under the control of its module.

## Effects do not choose an implementation

Effects never select an implementation.
The compiler chooses an implementation from the types alone, and only then checks the effects.
So changing only an effect annotation cannot change which implementation runs: it either changes the effects of the call, or makes the call an error.

An implementation therefore cannot fix the effect of a function in its input:

```ferlium,compile_fail
struct Task<T>(T)
trait Run<Self |-> ! E> {
	fn run(x: Self) -> int ! E;
}
// Rejected: this input only accepts pure functions.
impl Run for <Self = Task<(() -> int ! ())> |-> ! E = ()> {
	fn run(x: Task<(() -> int ! ())>) -> int {
		x.0()
	}
}
```

Use an effect variable, and expose it as an output effect of the trait if the methods call the function:

```ferlium
struct Task<T>(T)
trait Run<Self |-> ! E> {
	fn run(x: Self) -> int ! E;
}
impl<! E> Run for <Self = Task<(() -> int ! E)> |-> ! E = E> {
	fn run(x: Task<(() -> int ! E)>) -> int {
		x.0()
	}
}
run(Task(|| 1)) // 1
```

Two implementations that differ only by effects overlap, including when the difference is in a `where` clause.
A `where` clause can still require an effect: it is checked after the implementation is chosen, and a mismatch is an error.

## Current scope

Today, user code can:

- implement standard-library and user-defined traits
- write generic impls
- write impl-level `where` clauses
- use explicit trait input and output bindings in impl headers

User code still cannot:

- write per-method generic parameter lists inside traits or impls
- write method-local `where` clauses inside traits or impls

## What comes next

The next chapter introduces Ferlium's module system — how items in different modules refer to one another with `::` paths, how `use` declarations bring names into scope, and the role the host application plays in deciding what modules exist.
