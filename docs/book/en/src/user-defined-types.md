# User-Defined Types

Ferlium lets you model domain data with your own types: product types for combining fields and sum types for choosing between alternatives.
This chapter introduces these constructs and shows how naming types improves readability and safety.

## Type Aliases

Type aliases give a name to an existing type expression:

```ferlium
type UserId = int;
type Point = (int, int);
type PersonView = { name: string, age: int };
```

Aliases can also be generic:

```ferlium
type Pair<T> = (T, T);
type Mapping<K, V> = [(K, V)];
```

Generic aliases are expanded at each use site with the provided type arguments:

```ferlium
# type Pair<T> = (T, T);
# type Mapping<K, V> = [(K, V)];
let p: Pair<int> = (1, 2);
let m: Mapping<string, int> = [("a", 1)];
```

Aliases improve readability, but they do not create a new nominal type.
For type checking, they are treated as the underlying type.

## Product Types

[Product types](https://en.wikipedia.org/wiki/Product_type) group several values into a single value.
They are called “product” types because the number of possible values is the product of the possibilities of their components.

### Tuples

A tuple stores values by position.

```ferlium
let point = (10, 20);
let x = point.0;
let y = point.1;
```

Tuple access uses numeric projections (`.0`, `.1`, ...).

```ferlium
let nested = (1, (3, (2, 4, 5)));
let value = nested.1.1.2;
```

Each element can have a different type:

```ferlium
let mixed = (1, "hello", true);
```

### Records

A record stores values by field name.

```ferlium
let person = { name: "Ada", age: 36 };
let n = person.name;
let a = person.age;
```

Record access uses field projections (`.field_name`).

```ferlium
let cfg = { host: "localhost", port: 8080 };
cfg.port
```

If a field name collides with a keyword, use a raw identifier:

```ferlium
let event = { r#type: "click", r#pub: true };
event.r#type
```

### Inference with product types

Inference works naturally with tuples and records: the compiler infers field and element types from their construction and usage.

```ferlium
let pair = (1, true);              // inferred as (int, bool)
let user = { name: "A", age: 30 }; // inferred as { name: string, age: int }
```

## Sum Types

[Sum types](https://en.wikipedia.org/wiki/Tagged_union) let a value be one of several alternatives.
Each alternative — also called a **variant** — has a name and an optional payload of associated data.
The name of the alternative is called a **tag**.

```ferlium,ignore
None           // tag: None, no data
Some(42)       // tag: Some, data: int
RGB(255, 0, 0) // tag: RGB, data: (int, int, int)
```

At runtime, a value of a sum type carries exactly one tag, together with the payload of that alternative.
These types are called “sum” types because their number of possible values is the sum of the possibilities of their alternatives.

You can also define a sum type with an alias when you want to limit the alternatives to a specific set:

```ferlium
type Shape = Circle(float) | Rectangle { width: float, height: float };

let a: Shape = Circle(5.0);
```

The `|` syntax separates variant alternatives, not arbitrary value types.
Each alternative needs its own tag name:

```ferlium,compile_fail
// Wrong: bool and int are type names, not variant tags.
type Value = bool | int;
```

```ferlium
// Right: Bool and Int are tags carrying bool and int payloads.
type Value = Bool(bool) | Int(int);
```

The name `never` is reserved for the type of computations that never produce a value, so it cannot name a tag or a type.

### Standard library sum types

The standard library defines two commonly used structural sum types.

```ferlium
pub type Option<T> = Some(T) | None;
pub type Ordering = Less | Equal | Greater;
```

`Option<T>` represents the presence or absence of a value of type `T`.
`Ordering` represents the result of a comparison.
Both are type aliases. Their tags can also appear in other structural sum types.

You can qualify a tag with the alias name in a constructor or a `match` pattern.
For example, `Ordering::Less` has type `Ordering`, while bare `Less` can belong to any sum type containing that tag.
In `Option::Some(42)`, the payload determines the element type. For `Option::None`, the context supplies it.

### Inference with sum types

Inference works with sum types as well.
The compiler infers the type of a value from its construction and usage.
For example, the function:

```ferlium
fn none() {
    None
}
```

returns a value whose type includes the `None` variant, because the caller may choose any compatible sum type that contains `None`.

If you want to specify a particular sum type, you can add an annotation:

```ferlium
fn none() -> None | Some(int) {
    None
}
```

A bare variant tag can also appear directly in a type annotation.
If the name does not resolve to a generic parameter, type alias, struct, or enum, Ferlium treats it as a structural unit variant type:

```ferlium
let signal: Ready = Ready;
```

This means that `signal` has a sum type containing the unit variant `Ready`.
It does not require a prior enum declaration.

As we will see later, matching on a sum type also narrows the type to the relevant alternative, which is how you can access the payload data.
Also, this can constrain the set of valid alternatives.

## Nominal Types

Nominal types, sometimes called “newtypes”, are defined with a name and a structure, and they are distinct from other types even if their underlying structure is the same.
They make domain intent explicit and prevent accidental mixing of values that share the same underlying representation.

### Nominal Product Types: `struct`

A `struct` defines a new nominal product type.
It supports empty, tuple, and record forms:

```ferlium
struct Empty {}
struct Point(int, int)
struct Person {
    /// Display name.
    name: string,
    age: int,
}
```

Using a struct gives nominal identity to the type, so even if two structs have the same underlying fields, they are not the same type:

```ferlium
struct UserId(int)
struct ProductId(int)

let u = UserId(10);
let p = ProductId(10);

let raw = u.0;
```

Here, `UserId` and `ProductId` are distinct types, even though both wrap `int`.

### Nominal Sum Types: `enum`

An `enum` defines a new nominal sum type.
Each alternative can have its own payload:

```ferlium
enum Message {
    Quit,
    /// Text to display.
    Write(
        /// Message contents.
        string,
    ),
    Move {
        /// Horizontal position.
        x: int,
        y: int,
    }
}
```

Each variant (alternative) within an enum can be:

- unit-like (no payload), as with `Quit`
- tuple-like, as with `Write(string)`
- record-like, as with `Move { x: int, y: int }`

Construction uses `TypeName::VariantName`:

```ferlium
# enum Message {
#     Quit,
#     Write(string),
#     Move { x: int, y: int }
# }
let m1 = Message::Quit;
let m2 = Message::Write("hello");
let m3 = Message::Move { x: 10, y: 20 };
```

The same qualified variant names can be used in `match` patterns:

```ferlium
# enum Message {
#     Quit,
#     Write(string),
#     Move { x: int, y: int }
# }
# let message = Message::Move { x: 10, y: 20 };
match message {
    Message::Quit => 0,
    Message::Write(text) => len(text),
    Message::Move { x, y } => x + y,
}
```

## Generic named types

Named types can also be generic.

```ferlium
struct Box<T>(T)

enum MaybeValue<T> {
    Absent,
    Present(T),
}
```

This lets one named type definition work for many concrete types while keeping nominal identity.

Aliases to structs and enums can also be used in constructors and patterns.

Ferlium also supports explicit `where` clauses on generic named types, but the full syntax and meaning of explicit generic parameters and constraints are introduced later in [Explicit Types](./explicit-types.md).

## Recursive types

Type aliases and named types can refer to themselves, directly or indirectly, when the recursion goes through a sum type.
This is useful for lists, trees, and other recursive data structures.

```ferlium
type List<T> = Nil | Cons(T, List<T>);
```

Recursive enums work the same way:

```ferlium
enum Tree<T> {
    Leaf,
    Node(T, Tree<T>, Tree<T>),
}
```

The recursion may also pass through another type:

```ferlium
enum Tree<T> {
    Leaf,
    Node(NodeData<T>),
}

struct NodeData<T> {
    value: T,
    left: Tree<T>,
    right: Tree<T>,
}
```

Recursive product types are rejected unless the cycle goes through a sum type with a terminating branch.
For example, `struct Node { next: Node }` has no finite value, while `Tree` works because `Leaf` stops the recursion.

For generic recursive types, recursive references must pass the generic parameters through unchanged.
For example, `Tree<T>` is supported, but `Tree<(T, T)>` in the recursive position is rejected.

Recursive structural types are also inferred from unannotated recursive function bodies, under the same rules: the recursion must go through a variant with a terminating branch.

```ferlium
fn size(t) {
    match t {
        Leaf(x) => 1,
        Node(l, r) => size(l) + size(r),
    }
}
```

Here the type of `t` is inferred as the structural recursive variant `Leaf (A) | Node (Self, Self)`, where `Self` stands for the type itself.
A value of a structural alias with the same shape, such as `type Tree<T> = Leaf(T) | Node(Tree<T>, Tree<T>)`, can be passed to `size` directly.
This extends to mutually recursive structures, whether the values are consumed in matches or only built with constructors.

## Destructuring structured values

Tuples, records, and nominal product types can also be destructured in `let` bindings.
This includes tuple structs, record structs, nested destructuring, per-binding `mut`, `_` to ignore tuple elements, and `..` to ignore the remaining fields of named structs.

See [Bindings, Scope, and Mutability](./scope-and-mutability.md#destructuring-bindings) for the full syntax and examples.

## Structural vs Nominal Types

As seen in this chapter, Ferlium supports both structural and nominal reasoning.

- Tuples, records and sum types are [structural](https://en.wikipedia.org/wiki/Structural_type_system): compatibility depends on shape.
- Named types — `struct` and `enum` — are [nominal](https://en.wikipedia.org/wiki/Nominal_type_system): compatibility depends on the declared type name rather than on structure alone.

Example:

```ferlium
struct Age(int)
struct Person1 { age: Age }
struct Person2 { age: Age }

fn age_value(d) { d.age.0 }      // works for values with compatible structure
fn age1(d: Person1) { d.age.0 }  // requires exactly Person1
```

`age_value` can be used with either `Person1` or `Person2` because it depends only on the required structure.
`age1` is explicitly nominal and accepts only `Person1`.

### Note on `Repr`

Ferlium includes an internal marker concept called `Repr` that links a named type to the value representation it exposes. In practice, this is why projections and pattern matching behave uniformly across structural and nominal data, while named types remain distinct during type checking.

You do not write or define `Repr` yourself.
In IDE annotations, this relationship is shown compactly as `T ⇝ U`, read as "`T` is represented as `U`".
For example, a constraint like `T ⇝ U, U: { x: int, … }` means that values of type `T` expose a representation `U` on which structural operations such as field access are checked.

## Algebraic Data Types

Product and sum types are often called [algebraic data types](https://en.wikipedia.org/wiki/Algebraic_data_type) because they can be combined in ways that mirror algebraic operations: products correspond to multiplication of possibilities, and sums correspond to addition of possibilities.

Contrary to most languages, Ferlium has complete and orthogonal coverage of both algebraic data types and  structural/nominal types, so you can choose the right tool for the job without compromise.

## What comes next

The next chapter expands pattern matching for structured data, so you can inspect and branch on tuples, records, and variants directly.
