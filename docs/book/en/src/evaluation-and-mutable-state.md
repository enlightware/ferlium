# Evaluation and Mutable State

When you pass a variable to a function, can the function change its value?
That depends on how the function takes its argument.

## Values vs mutable references

- **By value**, the function receives the value of the argument and cannot change the caller’s variable.
- **By mutable reference**, the function can read and modify the caller’s variable.

Ferlium usually infers which of the two is needed from the function body.

```ferlium
fn plus_one(x) {
    x + 1
}

fn set_1(a) {
    a = 1
}

let mut n = 0;
let r = plus_one(n);
set_1(n);

(r, n)
```

The function `plus_one` computes a new value and does not mutate `n`.
On the contrary, because `set_1` assigns to its parameter, the call requires mutable passing.
To change only a local copy, write [`mut` before the parameter name](./scope-and-mutability.md#mutable-function-parameters).

## Creating and using a mutable reference

A function that needs mutable access takes its argument by **mutable reference**.
At the call site, write the argument as usual.
For example, `array_append` needs to modify the array you give it.

```ferlium
let mut a = [1];
array_append(a, 2);
a
```

```ferlium,compile_fail
let a = [1];
array_append(a, 2);
a
```

The first call updates `a` to `[1, 2]`.
The second is rejected because `a` is immutable.

In a function signature, `&mut` before the type makes the need for mutable access explicit.

```ferlium
fn push_zero(xs: &mut [int]) {
    array_append(xs, 0)
}

let mut data = [1, 2];
push_zero(data);
data
```

## Argument order

Ferlium first determines which function to call, then evaluates its arguments from left to right, and finally calls the function.
Each argument passed by value keeps the value it had when it was evaluated.

```ferlium
fn pair(a: int, b: int) { (a, b) }

fn advance(n: &mut int) {
    n += 1;
    n
}

let mut n = 4;
pair(n, advance(n)) // (4, 5)
```

The call reads `4` for the first argument, then `advance` changes `n` to `5`.
This works just like writing `let first = n;` followed by `pair(first, advance(n))`.

## Passing mutable references through helper functions

A helper can pass the same mutable access on to another function.

```ferlium
fn set_1(a) {
    a = 1
}

fn call_set_1(a) {
    set_1(a)
}

let mut a = 0;
call_set_1(a);
a
```

Ferlium infers that `call_set_1` needs mutable access to `a` because `set_1` does.

If you pass a function `f` to a helper, Ferlium assumes by default that `f` takes its arguments by value.
To let `f` change an argument, annotate its type.

```ferlium
fn set_1(a) {
    a = 1
}

fn apply(f: (&mut int) -> (), a) {
    f(a)
}

let mut a = 0;
apply(set_1, a);
a
```

Without the annotation, `apply(set_1, a)` is rejected, because `f` would take a value and `set_1` needs a mutable reference.

## Quicksort example

Quicksort uses mutable references to sort an array in place.

```ferlium
fn swap(a, i, j) {
    let temp = a[i];
    a[i] = a[j];
    a[j] = temp
}

fn quicksort(a, lo, hi) {
    if lo >= hi or lo < 0 {
        ()
    } else {
        let p = partition(a, lo, hi);
        quicksort(a, lo, p - 1);
        quicksort(a, p + 1, hi)
    }
}

fn partition(a, lo, hi) {
    let pivot = a[hi];
    let mut i = lo;

    for j in lo..hi {
        if a[j] < pivot {
            swap(a, i, j);
            i = i + 1
        }
    };

    swap(a, i, hi);

    i
}

let mut a = [5, 4, 11, 3, 2, 1, 0, 7];
quicksort(a, 0, len(a) - 1);
a
```

`quicksort`, `partition` and `swap` all update the original array.
In `swap`, `temp` keeps the old value of `a[i]` even after the next line overwrites that element.

## Overlapping arguments

A call can read a value and update the same variable.
For example, `array_append(a, a[0])` reads the first element before appending it.
Two arguments that both need mutable access must be disjoint.
Passing the same array twice by mutable reference is a compile-time error.

A mutable argument also has to stay valid until the call finishes.
Suppose `set` updates its first argument and `shrink` takes an array by mutable reference.
Ferlium rejects `set(a[0], shrink(a))` because it selects `a[0]` first, and `shrink` could remove it.

## Mutation is independent of effects

The effect system from the previous chapter tracks environment interaction and fallibility (`read`, `write`, `fallible`).

Mutable updates to Ferlium-owned values via mutable references are a separate mechanism from environment effects.
A function can be pure with respect to environment effects and still perform in-place mutation on values passed to it.

## What comes next

The next chapter explains how to control compiler optimizations and covers Ferlium's limits on nesting depth and type size.
