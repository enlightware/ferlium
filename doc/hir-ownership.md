# HIR Ownership and Value Dispatch

This document records the ownership invariants that MIR lowering should rely on.
It describes final HIR after type inference, dictionary and ownership elaboration, and final borrow and lifetime validation.
At that point all `LocalStorage::Deferred`, `PendingLocalClone::Unknown`,
`PendingLocalDrop::Unknown`, and `PendingTakeLocalValueMode::Unknown` placeholders have been
resolved, and every call site and function parameter has a concrete `ArgConvention`.

See `doc/abi.md` for the physical calling convention.
This document is about source-level ownership semantics and the HIR operations that preserve them.

## Values, Places, and Locals

A HIR expression either produces an owned value, denotes a caller-rooted place in existing storage, or drives a scoped yielded place.
Caller-rooted place-like nodes include `LoadLocal`, direct projections (`Project`), and call nodes whose selected implementation has `CallResultConvention::ADDRESSOR_PLACE`.
MIR does not treat every `LoadLocal` as an owned read: ownership transfer, clone, and copy are explicit HIR operations.

When a place-producing projection or call needs a non-place base, HIR generation stores that base in an explicit owned temporary local first.
The consumer then uses a normal place rooted at that temporary, and the surrounding `Block.cleanup` releases the temporary after the consumer.
Elaboration, which introduces this cleanup, keeps it after the consumer: what uses the place takes the cleanup over, whether a read of it, a call that takes it as an argument or as the function to call, or a scope that binds it.

Addressor-place call nodes are place-like nodes.
Native addressors are registered as subscript members when they model projection, and source subscript members without `yield` infer `SubscriptMemberConvention::AddressorPlace` from their body shape.
After HIR construction the selected call metadata is the source of truth: consumers handle any call node with `AddressorPlace` like a place when a place is required, or materialize it with `CloneValue` when an owned value is required.
A non-owning local may name the place while its storage lives.
Aggregates, closure captures and normal value returns require owned values.

### Subscripts and Projection Evidence

A subscript bundle is a `SubscriptType`, not a `FnType`.
Each selected `ref` or `mut` member is emitted as a member function, and the member definition plus selected HIR call metadata carry the wrapper call result convention.
An access through a named subscript is a direct call of the member that it takes, whether its access is known where it is written or only once types are solved.
The call names both members, which share one instantiation, until elaboration calls the one that the access selects.
An access through a subscript value is a `SubscriptApply`, which selects a member at the use site and carries that selected call metadata.

First-class subscript values carry the bundle identity and can carry hidden evidence for constrained generic use.
Generic projection evidence is passed as a real `SubscriptValue`.
Explicit projection subscripts can satisfy that evidence directly; for structural fields, the compiler generates internal addressor subscripts when evidence is needed.
Generated structural projection values currently do not need captured hidden evidence themselves.

A `FieldAccess` is an access to a field of a receiver whose type is not known where it is written.
Once inference answers its requirement, it becomes a projection of the stored field or a direct call of the declared subscript member, as when the type is known at once.
One whose receiver stays generic goes through subscript evidence at elaboration.
When a first-class subscript is used through an inferred abstract capability, the selected HIR call uses the yielded interface; a concrete addressor-place member may still be adapted by the runtime driver with no epilogue.

Subscript members split by body shape.
A member that contains `yield` uses `SubscriptMemberConvention::YieldedOnce`, or `YieldedQuietly` if nothing follows its `yield` but leaving its scopes; selected HIR calls carry the same convention, as `CallResultConvention::YIELDED_ONCE` or `YIELDED_QUIETLY`.
Both are driven alike; what differs is that a quiet slide cannot fail and cannot be told apart from an earlier one.
A member that serves reads, `ref` or `ref mut`, must yield quietly: reading a place has no "after", so only a `mut` member may act after its `yield`.

A `ref` member yields a value through an implicit `let`.
It can lend from its own storage or the receiver (its first parameter), including through a quiet accessor.
Values from other parameters need a copy because the caller protects only the receiver.

A `mut` body yields a writable place in the receiver or an owned local.
Snapshot analysis treats `yield` as a possible write to that place.

The yielded place is valid only while the accessor frame is suspended.
`WithYielded` runs the accessor to its single `Yield(place)`, binds that place to an internal non-owning `binding`, evaluates `body`, then resumes the accessor epilogue.
For an immutable local, `StoreLocal` can instead hold a quiet accessor until [block cleanup](#drops-and-cleanup).
A member that acts after yielding retains exclusive access to its mutable arguments until it finishes.
A quiet member releases those borrows at `yield`, but its frame stays alive.
If the result selects part of the receiver, the caller must still keep that selection valid.

If `body` exits by return, break, continue, or source failure, the accessor epilogue and normal frame cleanup are attempted before the transfer continues.
If an epilogue or cleanup action raises a second source failure while another source failure is already propagating, execution is poisoned by `FailureDuringCleanup` and no further Ferlium cleanup runs.
A sandbox violation always poisons immediately and bypasses cleanup.
If the accessor fails before yielding, no yielded binding exists and no post-yield epilogue runs.
See [mir-error-propagation.md](mir-error-propagation.md) for the MIR cleanup CFG and
[runtime-sandboxing.md](runtime-sandboxing.md) for executor poisoning.

A member without `yield` uses `SubscriptMemberConvention::AddressorPlace`, exposed on selected HIR calls as `CallResultConvention::ADDRESSOR_PLACE`, and keeps caller-rooted projection behavior.
Its place-producing base argument uses `Base` (or `MutableRef`) access, so the returned place remains rooted in caller storage rather than a short-lived copied argument.
When a subscript use must evaluate an addressor projection exactly once, HIR uses `WithPlace { place, binding, body }`.
`WithPlace` evaluates `place` as a caller-rooted place, binds it to an internal non-owning `binding`, and evaluates `body`.
It does not suspend an accessor and has no epilogue.
Its access mode is `Alias` for an implementation alias or `Exclusive` for an opened mutable
destination whose body must not access overlapping storage through another path.

Std `array_index` is a source subscript with `AddressorPlace` provenance, backed by the private native `buffer_slot` subscript; source array-index syntax resolves `array_index` and lowers through the addressor path.

### Access Chains and Call Arguments

Calls and subscript chains prepare their operands in source order.
In `x->[a](i)->[b](j)`, HIR prepares `x`, `a`, `i`, `b`, and `j` before opening `a` and then `b`.
Each step reads its receiver when it opens.
Even if `b` takes its receiver by value, `a` stays open through `b`.
Writing `let y = x->[a](i)` finishes any writeback from the first chain before `y->[b](j)` begins.

`WithChain` binds the place at the end of a chain to a local for its consumer.
If the root is a temporary, its scope encloses the chain.
Once inference knows the argument modes and field projections, it records `PlaceHolding` on each binding.

- **By value.** The consumer can read the place directly if the chain closes quietly and no write can change the value while it is needed.
  Otherwise elaboration copies the value at the point of the read and closes the chain before the next operand.
  A member that uses its receiver during writeback may need a copy even if only a later step writes to the receiver.
- **Mutable.** Each argument selects its place in turn.
  If `f` takes its first argument mutably, `f(xs[0], { xs = []; 1 })` is rejected because the second argument replaces the array.
  Several arguments can keep accessors suspended through the same call.
  The accessors close in reverse order, including on early return or failure.

### Local Storage

An immutable `let` can name its initializer's place directly.
If a write could change the value before its last use, the binding takes a snapshot at initialization.
The same rule applies to the scrutinee and payloads of a `match`.

An alias follows its source for overlap checks. A snapshot starts a new root.

`LocalDecl` is the ownership metadata for a local:

| Field | MIR-facing meaning |
|-------|--------------------|
| `slot` | Frame slot offset within the local value frame. Extra dictionary/evidence parameters use a separate index space. |
| `storage` | `NonOwning` names storage, `Owned` holds a value, and `Accessor` holds a quiet projection. Inference resolves `Deferred` before elaboration. |
| `clone` | If present, `StoreLocal` initializes the local by either a trivial copy or the returned result of `Value::clone(source)`. |
| `assignment_mode` | Reserved local metadata for distinguishing overwrites from initialization; current source locals use `Overwrite`. |

## Owned Materialization

Every final-HIR `Immediate` contains immutable constant data with a concrete `TrivialCopy` representation, so it never owns a resource requiring semantic clone or drop.
A unit-like struct constructor wraps a `()` immediate in a block carrying the named type; the immediate remains concrete even when the struct is generic or has a custom `Value` impl.
A managed source literal is materialized explicitly: for example, a string literal is a `StaticStr` immediate passed to the private `string_from_static` constructor, which produces an owned `string`.
Aggregate construction materializes managed literal leaves before assembling the runtime tuple, record, variant, or array.

Literal patterns use the same immutable representation data but compare it asymmetrically with runtime values.
In particular, `StaticStr` pattern data is compared directly with an owned runtime string; runtime text is never interned to perform a match.
Final-HIR validation checks immediate representation types and statically known pattern shapes.

When a context needs an owned value and the source is already an owned value, HIR can use that value directly.
When the source is a place, HIR must materialize ownership explicitly:

- Type not yet resolved after HIR construction: emit
  `CloneValue { source, clone: PendingLocalClone::Unknown }`.
- Concrete `TrivialCopy` type after dictionary elaboration: resolve to
  `ResolvedLocalClone::TrivialCopy`.
- Non-`TrivialCopy` value type after dictionary elaboration: resolve to a static or dictionary `Value::clone` dispatch.
- Local consumed as an owned result: emit `TakeLocalValue { id, mode }` and skip the matching lexical drop if it resolves to `MoveOwned`.
- If local ownership is not known yet, emit `TakeLocalValue { id, mode: Unknown }`, then resolve it to either a move or clone/copy after local storage is known.

Generic types are not treated as `TrivialCopy` for this purpose, even if the function has a `T: TrivialCopy` constraint.
They use the generic `Value` dictionary path.

Current lowering applies these rules in the main ownership-sensitive contexts:

- `let mut` initialized from a place owns a snapshot, using either trivial-copy mode or `Value::clone` mode.
- An immutable `let` follows the by-value rule above. A use that needs ownership takes the value at that use.
- Closure captures are materialized as owned values before `BuildClosure`.
  Inside the lambda, a capture is a read-only environment slot; the body names a capture of a mutable variable through a local initialized from that slot on entry, which owns a copy only if the body mutates it and otherwise aliases the slot.
- Function returns use `TakeLocalValue` when returning a local out of the current scope.
- Function calls use the explicit argument passing rules described below.
- Assignment targets may consume projections and addressor-place calls directly as places, subject to the usual mutability checks.
- Projections and addressor-place calls of non-place bases use explicit owned temporaries when consumed as places; if an owned result is needed, that place is then wrapped in `CloneValue`.
- An assignment opens its destination once with `WithYielded` or `WithPlace`.
  Compound assignment reads and writes the internal binding inside that single projection instead of duplicating the accessor.

## Drops and Cleanup

Lexical cleanup is represented by `Block.cleanup`, a list of locals in declaration order.
When a block is exited, cleanup runs in reverse order.
An immutable binding can keep a temporary or a quiet accessor alive after its last use.
Elaboration puts the initializer's hidden locals at the binding's position in the cleanup list.
An `Accessor` local resumes its member only if the call reached its yield.
An ordinary alias needs no cleanup.
For owned locals it applies the resolved `LocalDrop`: `Skip` reclaims only storage, while static and dictionary modes call `Value::drop` before discarding storage.
Once a semantic-drop action starts, the target lifetime has ended even if a sandbox violation stops execution before or during the drop body; the target is invalidated and must not be observed or retried.

Opaque native `Value::drop` methods use a consuming Rust adapter. It replaces the boxed target
with `Uninit` and runs the Rust destructor on the detached payload during the call. Subsequent
storage reclamation cannot destroy that payload again. This keeps the ordinary Ferlium
`&mut T` method signature; the Rust pointer entry is specified in [abi.md](abi.md).

Assignments to initialized storage carry an optional `Assignment::drop`.
Both forms evaluate the right-hand side first.
A replacement that must survive destination preparation is owned by a temporary with cleanup on every exit.
A failing right-hand side skips all destination inputs.
Compound assignment reads and writes through a single selection of the destination.
For a semantic drop, the prepared replacement is installed in the destination before the detached
old value is dropped. The destination remains initialized throughout cleanup; the resolved mode may be `Skip`.
The internal `builtin::init_place` operation writes uninitialized storage by constructing an
assignment without a destination drop; ordinary source assignment overwrites initialized storage.

Final-HIR evaluation and lowering must preserve this cleanup behavior on all exits:

- Normal scope exit runs the block's cleanup.
- A moved local is not dropped again.
- Source-failure edges attempt semantic drops for initialized owned locals created in the exited scope, in reverse order, before storage is reclaimed.
  `Value::drop` is source-infallible by contract.
- Accessor slides follow the source-failure and poisoning rules described under `WithYielded` above.
- `return`, `break`, and `continue` edges run the cleanup for each lexical block they exit.
- A value carried by `return` or `break` is prepared before cleanup runs: a local owned by the exited scope is moved with `TakeLocalValue`, while a still-live place is materialized with `CloneValue` or a trivial copy.
- If a transfer exits a `WithYielded` body, the suspended accessor epilogue runs before the transfer continues past the `WithYielded`.
  `WithPlace` has no epilogue; ordinary enclosing `Block.cleanup` still applies.

Function-entry locals are not represented by an extra cleanup block today.
They are non-owning views governed by the parameter's `ArgConvention`; the caller remains responsible for the argument's ownership and cleanup.
Direct scalar transport does not give the callee a semantic cleanup obligation.

## Block Sequencing

Blocks evaluate every node in `Block.body` in order.
Only the tail node is the block's value, but non-tail nodes are still semantic evaluation steps and must not be skipped by HIR consumers.
Inside a yielded-once accessor body, `Yield(place)` has type `never` because it suspends the accessor until the caller resumes the epilogue.
HIR construction enforces a single reachable, block-structured yield for such bodies; consumers may rely on that invariant.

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

HIR derives one of two source-level argument conventions from the callee type:

- `T` parameters use `Let`, giving immutable, non-escaping access for the duration of the call;
- `&mut T` parameters use `MutableRef`, giving exclusive mutable access to a place for the duration of the call.

Call nodes store this `ArgConvention` so eval and MIR lowering preserve the same access semantics without rediscovering them from incidental representation details.
For HIR bodies, the same convention is stored on `ModuleFunction.parameter_passing` for visible callee parameters, in declaration order.
Native/interpreter-only bodies provide the same visible metadata explicitly; context-native helpers that also receive hidden runtime arguments keep those separate from visible parameter passing.
That metadata intentionally stores no cleanup and no layout payload.

`Let` does not by itself require a clone.
The callee cannot mutate or retain the argument, and elaboration already inserts the normal ownership operations if the body later needs an owned value.
When a later write would change a value that a consumer still needs, settlement records a copy on the operand.
This includes a mutable argument of the same call that overlaps a value argument.
Elaboration inserts `CloneValue` at the operand's evaluation point and gives the copy a local of its own.
The clone dispatch selects a representation copy, a static semantic clone or a dictionary clone.
The scope of the copy handles its cleanup on every exit.
Two overlapping `Let` arguments may share; overlapping mutable arguments are rejected by the borrow checker.

For both named and indirect calls, the borrow checker assumes a yielded place may overlap the receiver.
A writable yield from a by-value receiver must belong to the member.

Arbitrary addressors may select overlapping places even for different
indices or field names. Disjointness is established only by structural projections or the known
std array-index member with distinct non-negative constant indices. Rooting and repeatability
alone do not establish disjointness. The same conservative paths govern `Let` snapshots.
Known structural fields keep their field identity before snapshot planning, so disjoint accesses
do not require a copy. Missing receiver provenance is treated as possibly overlapping, not as
evidence of independent storage. A yielded accessor is not itself a usable place: its scoped
driver supplies the binding whose provenance these checks follow.

The legality of `ResolvedLocalClone::TrivialCopy` remains a trait-solver decision during HIR elaboration and is independent of size.
Concrete value layout is not persisted in call metadata or `Module`; eval and later lowering compute it structurally from `Type` plus the owning module environment when implementing a representation copy.

`Let` calls should not hide temporary lifetimes in call metadata.
If a non-`TrivialCopy` `Let` argument is not already a place, HIR generation materializes it into an owned `$arg` local and wraps the call in normal `Block.cleanup`.
This keeps the cleanup visible to eval and MIR lowering as ordinary HIR.

Addressor-place calls use `Base` for a read-only parameter that can root the result and `MutableRef` for a mutable one.
A returned place can refer to storage in a receiver copy.
The copy stays alive through the use of the place, and a member cannot return that place as one rooted in its own caller's storage.

### Function Callee Lifetime

A first-class function expression is the first value operand of a call.
The same binding rule applies to the callee and to its arguments.
When a later argument can replace the function, the call uses a copy made before evaluating that argument.
The argument scopes close before the scope owning the copy.
A quiet frame can keep the function available through the call.
If closing an accessor would run observable work, the callee is copied and that accessor closes before the first argument.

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
