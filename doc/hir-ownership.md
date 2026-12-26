# HIR Ownership and Value Dispatch

Inference decides which reads need snapshots, and elaboration inserts the corresponding copies.
By the time MIR lowering begins, ownership transfers and cleanup are explicit and each call agrees with its callee on argument access.
See [inference](inference.md#argument-modes) for the type requirements and [the ABI](abi.md) for physical argument passing.

## Values, Places, and Locals

An expression can produce an owned value or identify a place in existing storage.
Reading a place does not transfer ownership.
For example, a local or a field can supply a value to a call without being copied.
Storing the value in an aggregate, capturing it in a closure or returning it by value requires ownership.

If a projection needs a place and its base is a computed value, a temporary owns the base.
The temporary lives through the use of the projected place, including any binding that keeps it alive.

### Subscripts and Projection Evidence

A subscript offers a read member (`ref`), a write member (`mut`), or both.
The access selects the member, whether the subscript is named or passed as a value.
A field access resolves to a stored field or a declared subscript.
For a generic receiver, the caller supplies projection evidence, using an addressor for a stored field.

A member can expose storage in two ways.

- An **addressor** returns a place within its first argument.
  The receiver must live through the last use of the place.
  `WithPlace` selects the place once and binds it for the body.
- A **scoped member** suspends at `yield`.
  `WithYielded` lets the caller use the place while the member's frame is alive, then resumes the member.
  An addressor can also satisfy this interface without suspending.

The part of a member that runs after `yield` is its *slide*.
A quiet slide only leaves scopes and cannot fail.
Every member that serves reads must be quiet.
Only a separate `mut` body may perform a writeback or other observable work after yielding.

A `ref` member yields a value.
It can lend storage from the receiver or its own frame, including through a quiet accessor.
A value borrowed from another parameter needs a copy because the caller protects only the receiver.

A writable `yield` must name a place in a mutable receiver or in storage the member owns.
It can forward a place returned by an addressor, such as an array element.
It cannot forward a place yielded by another scoped member.
The caller may change that place before the member resumes, so a writable `yield` counts as a possible write.

A member with an observable slide retains exclusive access to its mutable arguments until it finishes.
A quiet member releases those borrows at `yield`, even if its frame stays alive until [block cleanup](#drops-and-cleanup).
In either case the caller must keep the selected place valid.

If the member fails before yielding, there is no slide to run.
After a successful yield, a return, loop exit or source failure still runs the slide as part of cleanup.
A second source failure during cleanup or a sandbox violation poisons the executor and stops guest cleanup.
See [source failures](mir-error-propagation.md) and [executor poisoning](runtime-sandboxing.md).

Standard array indexing uses an addressor, so selecting an element needs no suspended frame.

### Access Chains and Call Arguments

An immutable binding and a by-value argument both preserve the value at the point of the read.
The caller evaluates the callee first, then the arguments from left to right.

In `x->[a](i)->[b](j)`, the chain prepares `x`, `a`, `i`, `b` and `j` in order.
Each step reads its receiver only when it opens, so a change to `x` while evaluating `j` can affect the receiver of `a`.
Even if `b` takes its receiver by value, `a` stays open through `b`.
Closing the whole chain in reverse order keeps writebacks nested, even on failure.
Their order is independent of how each member takes its receiver, which the call site does not show.

- **By value.** The consumer can read in place if the chain closes quietly and no intervening write can change the value it needs.
  Otherwise it takes a snapshot at the read and closes the chain before the next operand.
  A member that uses an input during writeback may need a snapshot even if only a later step in the chain changes that input.
- **Mutable.** Each argument selects a place that must remain valid through the call.
  If `f` takes its first argument mutably, `f(xs[0], { xs = []; 1 })` is rejected because the second argument replaces the array.
  Several disjoint arguments can keep accessors open through the same call.
  They close in reverse order, including on early return or source failure.

### Local Storage

An immutable `let` can name its source directly, even if the source is mutable.
If a write to the source can reach a later use, the binding takes a snapshot at initialization.
An alias shares its source's root for overlap checks, while a snapshot starts a new root.
The same rule applies to the scrutinee and payloads of a `match`.
A `let mut` binding always owns its value.

An `Accessor` local names a place yielded by a quiet member and keeps the member suspended until block cleanup.
A write after the last read needs no snapshot, even if a temporary or a quiet accessor stays alive until block exit.
Tying cleanup to scope keeps the order of effects predictable when a later read is added or a copy is eliminated.

## Owned Materialization

Every final-HIR `Immediate` contains immutable constant data with a concrete `TrivialCopy` representation, so it never owns a resource requiring semantic clone or drop.
A unit-like struct constructor wraps a `()` immediate in a block carrying the named type; the immediate remains concrete even when the struct is generic or has a custom `Value` impl.
A managed source literal is materialized explicitly: for example, a string literal is a `StaticStr` immediate passed to the private `string_from_static` constructor, which produces an owned `string`.
Aggregate construction materializes managed literal leaves before assembling the runtime tuple, record, variant, or array.

Literal patterns use the same immutable representation data but compare it asymmetrically with runtime values.
In particular, `StaticStr` pattern data is compared directly with an owned runtime string; runtime text is never interned to perform a match.
Final-HIR validation checks immediate representation types and statically known pattern shapes.

An owned result can go directly to its consumer.
For a place, `CloneValue` makes an owned copy.
A concrete `TrivialCopy` type permits a representation copy.
Other types use static or dictionary dispatch to `Value::clone`.
Generic code uses the dictionary even with a `T: TrivialCopy` constraint.

A use that needs ownership can copy an immutable binding at the use.
When a local leaves its scope as a result, `TakeLocalValue` can instead move an owned value and cancel its lexical drop.

A closure owns its captured values.
Each invocation can read a capture directly from the environment.
If the body mutates a capture, it works on a local copy initialized on entry.

## Drops and Cleanup

Lexical cleanup is represented by `Block.cleanup`, a list of locals in declaration order.
When a block is exited, cleanup runs in reverse order.
Temporaries and quiet accessors held by an immutable binding are cleaned up at its position in that order.
An `Accessor` local resumes its member only if the call reached its yield.
An ordinary alias needs no cleanup.
For owned locals, cleanup applies the resolved `LocalDrop`.
`Skip` reclaims only storage, while static and dictionary modes call `Value::drop` before discarding storage.
Once a semantic-drop action starts, the target lifetime has ended even if a sandbox violation stops execution before or during the drop body; the target is invalidated and must not be observed or retried.

Opaque native `Value::drop` methods use a consuming Rust adapter. It replaces the boxed target
with `Uninit` and runs the Rust destructor on the detached payload during the call. Subsequent
storage reclamation cannot destroy that payload again. This keeps the ordinary Ferlium
`&mut T` method signature; the Rust pointer entry is specified in [abi.md](abi.md).

Plain and compound assignments evaluate the right-hand side before selecting the destination.
A replacement that must survive destination preparation is owned by a temporary with cleanup on every exit.
A failing right-hand side skips all destination inputs.
Compound assignment reads and writes through a single selection of the destination.
While the destination is open for writing, overlapping access through another path is forbidden.
For a semantic drop, the prepared replacement is installed in the destination before the detached
old value is dropped. The destination remains initialized throughout cleanup; the resolved mode may be `Skip`.
The internal `builtin::init_place` operation takes its destination first and initializes it without dropping a previous value.

Final-HIR evaluation and lowering must preserve this cleanup behavior on all exits:

- Normal scope exit runs the block's cleanup.
- A moved local is not dropped again.
- Source-failure edges attempt semantic drops for initialized owned locals created in the exited scope, in reverse order, before storage is reclaimed.
  `Value::drop` is source-infallible by contract.
- `return`, `break`, and `continue` edges run the cleanup for each lexical block they exit.
- A value carried by `return` or `break` is prepared before cleanup runs: a local owned by the exited scope is moved with `TakeLocalValue`, while a still-live place is materialized with `CloneValue` or a trivial copy.

Function-entry locals are not represented by an extra cleanup block today.
They are non-owning views governed by the parameter's `ArgConvention`; the caller remains responsible for the argument's ownership and cleanup.
Direct scalar transport does not give the callee a semantic cleanup obligation.

## Block Sequencing

Blocks evaluate every node in `Block.body` in order.
Only the tail node is the block's value, but non-tail nodes are still semantic evaluation steps and must not be skipped by HIR consumers.
A scoped member has a single reachable, block-structured yield.
`Yield(place)` has type `never` because it suspends the member until the caller starts the slide.

HIR generation makes discard cleanup explicit for non-tail values that need semantic `Value::drop`.
In that case, the generation stores the discarded value in a generated owned local, wraps that store in a block, and records the local in that wrapper's `Block.cleanup`.
MIR lowering treats these wrappers like ordinary blocks: it lowers their body, runs their cleanup on every exit, and ignores their unit result as the enclosing block's non-tail value.
For any non-tail node, MIR lowering preserves evaluation order and effects, ignores the produced value as the enclosing block value, and preserves any nested or enclosing `Block.cleanup` obligations.

## Clone and Drop Dispatch

Final HIR stores hidden evidence in an immutable function-scoped binding graph. A binding is an
extra parameter, a static dictionary/subscript/storage choice, or a dictionary/subscript definition
constructed over earlier bindings. Construction is interned by definition identity and ordered
capture bindings, evaluated once at function entry, and creates no value borrow, liveness use, or
drop obligation.

Clone and drop dispatch are specialized by site.
Before dictionary elaboration, `Unknown` means the final type is needed to choose the implementation.

`LocalClone` resolves to one of:

- `TrivialCopy`, which copies a concrete value representation without `Value::clone`.
- `Static(FunctionId)`, which calls a concrete generated or trusted `Value::clone`.
- `Dictionary(EvidenceBindingId)`, which loads `Value::clone` from a closed evidence binding.

`LocalDrop` resolves to one of:

- `Skip`, which reclaims storage without semantic `Value::drop`.
- `Static(FunctionId)`, which calls a concrete generated or trusted `Value::drop`.
- `Dictionary(EvidenceBindingId)`, which loads `Value::drop` from a closed evidence binding.

The `Value` method signatures are:

- `clone(source: T) -> T`
- `drop(target: &mut T)`

Both methods have an empty effect type.
In particular, semantic drop cleanup does not add source-level fallibility.
`clone` semantically produces a fresh owned value. MIR lowering may still use the
normal caller-allocated return convention to write that result directly into its
final destination slot.

The defining module supplies the compiler-generated `Value` implementation for a named type. When
the type and `Value` are publicly nameable, that implementation is selectable by other modules;
its generated method bodies remain private to the defining module. Consequently a public type with
a private representation shares one canonical ownership implementation without exposing that
representation or permitting a consumer to define a competing implementation.
Safe source cannot provide custom `Value` implementations or layout constants. Trusted source and
native registrations must uphold the ownership and layout contracts, including destruction of
owned members and backing storage.
Generated clone and drop bodies use the same concrete `TrivialCopy` predicate as ordinary ownership
elaboration: a qualifying value is cloned by copying its whole representation and needs no semantic
drop, while generic or managed structure retains member-wise `Value` dispatch.

For `Dictionary(id)`, `id` indexes the function's evidence-binding graph; it may resolve to a caller
parameter, static evidence, or a locally constructed closed dictionary. The dictionary entry is
selected with `VALUE_TRAIT.dictionary_method_index(...)` and carries the hidden captures required by
the selected implementation.
Extra dictionary/evidence parameters do not have matching `LocalDecl`s and do not affect source-level local slots.
MIR lowering may choose a physical ABI layout that packs evidence and values together, but that packing is not part of HIR ownership semantics.

Dispatch sites are:

- `StoreLocal` with `LocalDecl::clone`: clone, then store the returned value into the local's storage.
- `CloneValue`: clone or copy a place into a fresh owned temporary result.
- `DropValue`: conditionally drop an initialized place. Generated structural `Value::drop` bodies
  use it for member and variant-payload places that are not block locals.
- `Block.cleanup` with `LocalDecl::drop`: drop an owned local at scope exit.
- `Assignment::drop`: drop the overwritten destination value.

`Block.cleanup` schedules local cleanup on block exits; `DropValue` performs one explicit
place-targeted drop. Both test the target's initialization state before dispatching `Value::drop`.

## Call Argument Passing

The callee's signature determines the access granted by each argument.
The caller keeps any temporary that supplies the argument alive throughout that access.

| Convention | Access |
| --- | --- |
| `Let` | The callee can read the value for the duration of the call. |
| `Base` | An addressor can return a place within this read-only receiver. The caller keeps the receiver alive through the use of the result. |
| `MutableRef` | The callee has exclusive mutable access to the selected place. |

Two `Let` arguments can share storage.
If a mutable argument overlaps a value argument, a snapshot preserves the value.
Two overlapping mutable arguments are rejected.
An addressor can return a place within a receiver snapshot, but that place cannot escape the snapshot's lifetime.

The same overlap rules apply to snapshots and mutable access.
Distinct stored fields and distinct non-negative constant indices of a standard array are disjoint.
Different names or indices alone cannot prove that two custom projections are disjoint.
If the root is unknown, the accesses may overlap.

For both named and indirect calls, a yielded place may overlap the receiver.
The exception is a writable yield from a by-value receiver, which must use the member's own storage.

### Function Callee Lifetime

A first-class callee follows the same [by-value rule](#access-chains-and-call-arguments) as its arguments.
If an argument can replace the function, the call uses the value saved before the first argument.
The argument scopes close before the scope that owns the saved function.

### Semantic and Physical Argument Passing

The semantic convention is derived at call construction/elaboration time and stored on call edges.
Target-specific ABI lowering later chooses physical transport.
`MutableRef` lowers to exclusive mutable access to caller storage.
`Let` may lower to a direct scalar or shared indirect access.
When overlap analysis inserted a snapshot, an indirect `Let` must point to that snapshot rather than the original mutable place.

## Function Values

Function surface types do not create user-visible `Value` dictionary requirements.
Their `Value` implementation is compiler-provided and uses the closure payload metadata stored in the function value.

`FunctionClone` returns a function value with a cloned closure environment.
`FunctionDrop` drops the owned closure environment stored in a function value.
If a function value has no owned closure environment, these operations are no-ops.

For closures with captures, `BuildClosure` stores:

- hidden dictionary/evidence captures, which are not semantically dropped as `Value`s;
- owned value captures, already materialized by the rules above;
- a `captures_value_dictionary`, the `Value` dictionary for the tuple of owned captures.

MIR makes this closure environment visible as data.
Clone/drop for a function value must call the captured-environment dictionary, not host-language clone/drop.

## Trait Dictionaries and Associated Constants

Dictionary elaboration rewrites transient `GetTraitMethod`, `GetTraitAssociatedConst`, and `GetTraitDictionary` nodes into explicit dictionary/evidence nodes. A closed dictionary combines a module-owned static definition with ordered captured evidence; projecting an entry yields a callable with the trait entry's visible signature and those captures as hidden arguments.
MIR lowers the elaborated form.

Every runtime dictionary entry is a function: trait methods occupy the first entries, followed by associated constants as zero-argument getter functions.
The getter owns literal materialization, so each access to a managed associated constant produces a fresh owned value.

Associated constants use the same dictionary projection as methods: elaboration emits a
zero-argument `CallDictionaryFunction` through the selected closed dictionary, whether that
dictionary is static, constructed, or supplied by the caller.
Compiler-owned `Value::SIZE` and `Value::ALIGN` metadata may still be inspected directly while computing concrete layouts.
At runtime their getters carry generic layout metadata like any other associated constant, but they are not the source of truth for concrete layouts.

## Non-Contracts of the Boxed Interpreter

The current boxed interpreter still has helper paths such as boxed native `TrivialCopy` copying and interpreter-only `ValOrMut::Ref` call arguments for borrowing existing boxed storage. It also physically over-boxes variant payloads, while each `Value::Variant` separately records whether the canonical payload representation is inline or indirect; representation-copying a trivial variant preserves that mode but allocates a fresh interpreter box, and raw interpreter-storage reclamation remains separate from semantic `Value::drop`.
These are interpreter implementation details, not language or MIR contracts.
MIR lowers `CloneValue` with `TrivialCopy` mode as a storage copy and lowers clone/drop through the explicit dispatch described above.
