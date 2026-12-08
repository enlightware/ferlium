# MIR optimization

How optimized MIR is produced: the passes, the order they run in, and the rules that decide where a
pass belongs. This document describes the implemented design.

Related documents: [mir-ir.md](mir-ir.md) for the IR itself,
[generic-instantiation.md](generic-instantiation.md) for how a call site records its callee's
instantiation, [runtime-sandboxing.md](runtime-sandboxing.md) for the compile-time execution
contract.

## Staging

Optimization is **opt-in and binary** — one flag per compiler session, off for IDE and REPL work, on
for shipping. There are no levels.

A module's artifacts hold two monotone stages: `raw_mir` as the emitter produced it, and
`optimized_mir`, built at most once. `ModuleArtifacts::mir` selects the stage the *asking session*
wants rather than preferring whatever exists — module revisions, the standard library above all, are
shared between sessions, and a session enabling optimization must not change what another executes.

With the flag off the compiler produces byte-identical MIR to an unoptimized build.

## The driver

Per module, from the optimization hook, which runs after the module entry is installed so the
module's own functions are visible. There is no whole-program pass and no cross-module fixpoint: a
module is optimized once, against immutable revisions of its dependencies.

Per function (`mir::pass::optimize_function`):

```text
for round in 0..MAX_ROUNDS:
    normalize, to a fixpoint:
        load CSE      // read a place nothing wrote since an earlier load as that load's value
        close dicts   // a dictionary closed over static evidence alone becomes static evidence
        fold          // constant/semantic folding, devirtualization; block merging in its own edit
        call CSE      // merge repeated addressor and trivial value calls before copying bodies
        copy forward  // coalesce redundant trivial-copy storage
        store forward // read single-store cells as their stored values
        place CSE     // merge repeated subfield and dictionary-entry places
        clone borrowing // redirect read-only clone lifetimes to a source that outlives them
        terminal moves  // move a private local's last ownership into its clone destination
        absent drops    // remove drops of storage that no path has initialized
        managed split   // split local products owning managed fields
    specialize    // point generic calls at concrete copies
    inline        // budget-limited; block merging inside its own edit
    stop if neither expanded anything
normalize          // once more if the last round still expanded
shadow tag tests  // test a local variant's tag through a boolean its stores keep in step
branch forward    // bypass booleans stored in branch arms only to control a second branch
peephole          // collapse small local CFG/value patterns
boolean flow      // repeat while the body shrinks: store forward, negation, branch forward
string rewrites   // fuse static construction into appends; forward self-prefixed builders
narrow invokes    // call a direct callee that cannot fail without an error edge
bounds checks     // prove array indices in range and remove checked access/failure edges;
                  // check a range loop's remaining indices once, before the loop
discarded results // remove unread TrivialCopy result places exposed by inlining
dead proven calls // remove unused chains of known-total numeric or proved-returning script calls
dead stores       // remove unread initialization overwritten on every following path
LICM              // hoist initialized copyable reads and invariant terminating pure direct calls
dce               // on every body, not only a changed one
stack markers     // drop a mark duplicating one already held, and restores that pop nothing
dead snapshots    // collect stack saves whose last restore disappeared
repeat while the body shrinks:
    stack markers     // on a repeated sweep: rewrites below concatenate arms' restores
    boolean flow      // cleanup and outcome simplification expose new boolean flow
    tail merge        // merge equivalent regions, collapse equal edges, and fold empty blocks
    finite domains    // collapse exhaustive tests; materialize Boolean results
    dead proven + dce // after each rewrite, collect its newly dead predicate
narrow invokes    // again: forwarding in the cleanups names callees too
finish            // restores canonical form without exposing the intermediate body
```

Then `MirArtifacts::optimize` drains the specializations those rounds requested as a worklist, since
optimizing a specialization may request more. It then shares the specialized bodies that became
identical under optimization, forwards provable last-use arguments into owned ABI variants, drops
the specializations nothing calls, drops dead specialization evidence, and verifies every final
declared and generated body exactly once before installing the optimized artifact.

**Why the rounds.** Specialization makes a generic callee concrete, inlining copies it and binds its
dictionary parameters to constants, folding resolves the callee's `dict_entry`s into known functions,
and the calls that become direct are new candidates for all three. One pass cannot express that
cycle.

**Normalize, then expand.** The rounds separate two kinds of rewrite. Specialization and inlining
*expand* code and are bounded by budgets; the passes before them *normalize* a body, shrinking or
canonicalizing it, and run until none applies (`mir::pass::normalize`). The inliner therefore
always prices and copies a settled body, and a round is spent only on expansion. Normalization is a
worklist over pure passes in a fixed order: a change makes every later pass pending, plus the
earlier passes it is known to enable (store forwarding and place CSE expose load CSE, place CSE
exposes call CSE), and a pass that may enable itself says so with its rewrite (folding, when it
produced something known; copy forwarding, whose forwardings chain). Fold comes first among the
heavy passes: it is what makes arguments known, and it shrinks a function before the inliner
measures it against the growth budget.

**Callees are optimized before their callers.** `MirArtifacts::optimize` walks the module's call
graph (`mir::pass::call_graph`) in strongly connected components, callees first, and publishes a
component's bodies only once all its members are done. A dictionary of the module names its
methods, so passing one is an edge to them: a blanket impl's thunks are then optimized before the
caller whose specialized callee reaches them. Inlining and specialization read a
finished callee optimized and any other body of the module raw, so members of a recursive component
read each other raw and no decision depends on the order within one. A dependency is optimized
before its dependents and immutable, so its bodies are always read optimized. This is LLVM's CGSCC
order, also followed by GCC and rustc: each callee is simplified once, arrives at its final size for
the inline budget, and its callers' passes must accept their own output.

**A specialization is optimized before its callers read it, when its inputs are final.** One
created from a final body (a dependency's or a finished component's) is optimized as soon as a
caller is about to read it, and callers read the optimized body. The result is kept only if every
body that optimization read was final too, so it does not depend on when it was computed; otherwise
it is abandoned and the worklist optimizes it once every declared body is finished. Until then,
callers read it as created (`monomorphize::Progress`).

**Each module answers for the callees it owns.** `SemanticCallees` (`mir::pass::stage`) resolves a
callee to its source function and reads its summaries. The module being optimized resolves through
its specialization table; a dependency, including specializations its own optimization appended,
through its optimized artifact, which is complete and immutable because dependencies are optimized
first.

**Termination** rests on independent bounds: the dataflow lattice is monotone within a run,
inlining is bounded by its growth budget and the non-recursive restriction, `MAX_ROUNDS` bounds the
expansion rounds, and normalization stops after a fixed number of runs per pass, a cap that a body
never reaches unless two rewrites undo each other. Work per function is a product of named
constants.

**Order within normalization.** No normalizing rewrite undoes another, so normalization cannot
cycle. It is not confluent: some rewrites compete for the same opportunity, such as clone borrowing
and a terminal move of the same clone. The fixed pass order decides between them, so the result is
deterministic.

**Passes, not operations, on the worklist.** Most values travel through cells, so a fact about a
cell depends on every store that reaches its loads, not on def-use edges. Revisiting only the
operations a rewrite touched would therefore gain little: each pass stays a whole-function analysis
returning a rewritten copy, so no analysis is ever stale.

## Overwritten `TrivialCopy` stores

After all value-changing rewrites, a backward CFG liveness pass removes a `store` to a local
concrete-`TrivialCopy` `alloca` when every path replaces that exact whole place before a read. It
recognizes direct `store`, `memcpy`, and infallible caller-provided call-result places as writes, and direct
loads or representation transfers as reads. This removes the initialization in `let mut y = 0; if
b { y = x } else { y = x + 1 }; y` while retaining it if one branch reads `y` first.

The proof intentionally stops at exact roots: subfields, a candidate passed as a call argument,
and ownership transfers *into* the candidate reject the local. It runs immediately before ordinary
storage DCE, which can then remove any allocation or literal made wholly unread.
Stores that consume a freshly constructed owned value are retained, even when their destination is
`TrivialCopy`, because removing them would orphan that value's required consuming use.
Removing a dead store also prunes constants which it leaves unreferenced.

A source-fallible call is an `invoke` terminator, so its result place is deliberately outside this
first pass; the error edge and cleanup would need their own proof. DS has its own strict operand-role
scan rather than reusing the broader escape analysis: that analysis admits `Let` call arguments,
while DS permits only direct reads and whole-place writes of the local root. Any unmodelled use
rejects the candidate, so a future MIR operation cannot silently broaden the rewrite.

## Ownership-copy elimination

Final DCE handles the ownership-safe subset of managed storage separately from store liveness.
A semantic clone whose destination is never observed is removed together with the drops ending
that cloned lifetime. This includes a complete dead local lifetime across cleanup
edges and an exact same-block clone/drop pair before the cell is reused. The latter rejects any
read, projection, call argument or other alias-producing use of the local root.

A private local's last ownership can also move into its clone destination, including another local
or a field of a returned aggregate. Read-only borrowing runs first because it can eliminate the
destination storage entirely. The terminal ownership-forwarding rule walks every path from the
clone: the source and its derived places may only be dropped there, and each such drop must be
dominated by the clone, so that no path reaches it without moving the source. A consumer copying the
iterator it receives, such as `sum`, ends this way: the caller drops its own iterator at the exit,
blocks later. Each block is walked with the source still live or already dropped: a restore that
may release the source's storage, because its marker was not saved after the source's allocation,
must follow the drop. Shared place provenance and access classification reject escaping aliases and
scoped accessors. The source must be a whole local allocation with a static layout; borrowed
parameters and managed source fields remain outside this rule. Values needing a run-time layout
witness retain their clone, as in owned-ABI forwarding. Rewriting the clone to `move` removes the
drops the walk found, retaining cleanup on paths that do not run the clone. The destination retains
its original ownership obligations; ordinary DCE collects the unused clone/drop dispatch evidence. A
syntactic scan admits only whole alloca sources also dropped whole, before deriving provenance and
value roles. Escape classification is limited to those candidate roots. In a loop, a new allocation
of the source starts a fresh lifetime, so later uses of that allocation do not prevent moving the
previous value. This stopping rule requires whole-place-only uses: derived aliases might still refer
to an older allocation and keep the walk going. Reinitialization by a store alone is not a fresh
allocation.

Read-only clones have a separate lifetime proof: readers borrow the source while its value and
storage remain valid, and the clone's cleanup drops disappear together. The proof follows both
normal and failure paths to cleanup, using immutable, non-escaping argument contracts and storage
roots rather than recognizing particular callees. CSE and clone borrowing share the place-origin
analysis, including caller-rooted addressor results held in private, single-writer pointer slots.
Caller-rooted provenance does not imply write permission: readers with mutable signatures require
structural storage, retaining a copy when the source is an addressor referent with unproved permissions.
For example, a local string copy used only by `len` can read the original instead, including across
read-only loops. A two-state CFG walk checks both absent and active lifetimes at joins, rejecting
reconstruction while active and requiring cleanup before every finite exit. An exit that abandons
the frame (`effect_violation`, a failure during cleanup or an invariant failure) needs none: no
later operation drops the copy or reads its source, as when an inlined callee's `effects_unsafe`
index fails. It does not require loops to terminate. A `clear` of the clone's destination also ends its lifetime: by contract, that
place has no pending drop. Those clears disappear with the clone's drops, so they cannot invalidate
the borrowed source. Stack restores preserve parameter storage; local sources use a lazy, cached
must-analysis of markers that protect the current allocation incarnation. Reallocation invalidates
older marker facts, and joins intersect them. Unresolved aliases, consuming uses, unproved storage
preservation and suspension inside the borrowed lifetime retain the copy.
A copy into a field of a local product, such as an inlined array iterator holding the array it
reads, is borrowed once the managed split below has made the field a local of its own.
Whole moves between private locals carry the copy on: the walk tracks which local holds it, so an
element a `filter` accepts and moves into its consumer's payload still reads the collection.
Borrowing repeats until no clone is borrowed, because a borrowed copy of a collection makes the
elements cloned out of it rooted in its source too.
This runs after the semantic rounds settle, before DCE removes the unused destination storage.

## Discarded `TrivialCopy` results

Inlining exposes the callee's writes into a discarded call's throwaway result allocation. DCE
removes a concrete `TrivialCopy` root, its subfield place derivations, and its `store`, `memcpy`,
move and `clear` uses when nothing reads or otherwise observes any place in that tree: moving a
`TrivialCopy` value copies its bytes, so the absent source it leaves owns nothing. Computations
feeding those writes remain, so mutations, failures and termination are preserved. The semantic
driver skips this scan unless the inliner changed the function; the physical stage runs it with
its other shrinking passes, where it removes the element a specialized drop loop takes out of a
buffer of trivial values.

A trivial variant shell is removed with its stores when no other use survives. A read, being
moved from, call result, drop, terminator operand or unknown role rejects the complete root. Managed results and
non-inlined calls remain unchanged.

## Placement rules

Five rules, which apply to any new pass.

1. **Internal pass edits restore canonical form but do not cross a verification boundary.** The
   optimizer owns every intermediate body, then verifies final artifacts once after whole-module
   cleanup. Raw lowering, generated specialization/substitution inputs consumed by another pass,
   and final optimized artifacts remain checked boundaries. Keep related canonical cleanup in the
   pass that creates it to avoid another body decomposition and reconstruction.
2. **A rewrite that cannot enable another rewrite must not buy another run.** `Folded` carries
   `warrants_another_round` for this, which in normalization decides whether folding runs again.
   Devirtualization sets it false: the callees a dictionary entry resolves to are overwhelmingly
   natives, which cannot be inlined and only fold with known arguments, so another run finds
   nothing.
3. **Reuse an analysis rather than building a second one.** The dataflow analysis is the cost of most
   rewrites. Devirtualization rides along with folding for this reason; it needs no sweep of its
   own, since the rounds always end with a normalization.
4. **Cleanup runs on every body**, not only on one a pass changed. A specialization arrives already
   carrying dead code, so "nothing changed it, so nothing is dead" does not hold.
5. **A pass belongs in normalization only if its output feeds folding, specialization or
   inlining.** Normalizing passes expose known arguments and callees, or shrink a body before the
   inliner prices it. The ownership canonicalizations are among them: splitting an inlined adaptor
   product exposes its callback field as a known callee to fold and inline in the next round, and
   borrowing and moving clones shrinks the body the inliner prices. Passes that consume the settled
   body and feed nothing back stay after the rounds: bounds checks, LICM and cleanup. Normalization
   does not run again after them: what they leave, such as a load repeated once a removed bounds
   check merged the blocks around it, makes no measured difference to the Wasm code. A normalizing pass runs at
   least once per round and again whenever an earlier pass changes the body, so moving one there
   needs an opportunity the later passes miss. A normalizing pass that enables an earlier one must
   be listed as such, or the fixpoint misses it.

## Folding

Runs a forward dataflow analysis to fixpoint and replaces calls it can evaluate at compile time.
Lattice per register and per `(place root, field path)`: `Unknown | Known(Const) | Outcomes | Uninit`, where a
root is an `alloca`, a parameter, or a `dict_entry`'s cell. `Const` includes scalar/tuple literals,
symbolic functions, recursive static evidence, closed functions and variant tags, plus a constructive array recipe of known
`TrivialCopy` elements; the latter is not a mutable array stored in the constant pool.

A call folds when the callee is statically known, every visible argument arrives by `Let`, every
argument holds a known literal, tag, captureless function or constructive array, every evidence
operand is recursively static, the effects and result convention permit compile-time evaluation, and
the result can be reified as MIR. `call f(a, b, ret)` becomes `store @cN to ret` for an immediate
result, `store function to ret` for a captureless function, or `build_array` directly into `ret` for
an array of `TrivialCopy` elements. A tag, a variant whose cases all carry unit, becomes its shell.
An owned string becomes a bounded `StaticStr` constant plus the terminal `string_from_static` call
that constructs a fresh value in `ret`; that constructor is not itself folded back into the same
recipe. A capturing closure cannot be named by a bare function operand without losing its
environment and remains a runtime call. The surrounding scaffolding is left correct but dead for
`dce`.

Unit arguments are the one case that needs no place fact: every initialized value of type `()` is
the same literal. This lets a native call such as `Value<()>::to_string` fold even when its operand
is a field projected from an otherwise unknown aggregate parameter.

Two entries need no known argument at all. `Num<int>::from_int` is the conversion every integer
literal is desugared into, and at `int` it converts nothing, so the call becomes a copy of its
argument. That case is rarer than it sounds — std leaves no such call, since a literal argument is
known and folds outright — but a specialization at `int` of a generic body can. `not` has no MIR operation of its own, but `comp_eq value false` is exactly it, so the
call becomes that comparison — which is also what puts the value where the later passes can read
it, a call being opaque to all of them. Both step aside for a *known* argument: evaluating the call
outright yields a constant, which beats copying the cell that held it or comparing it at run time.

The pass also names the constants a `build_array`'s element slots hold, rather than reading them
back out. An element operand may be a materialized value as readily as a place — verification admits
either, and the reification above already emits the constant form — but the lowering of a source
array literal stores each element into a fresh slot only for the construction to read it straight
back. Substitution is per operand, so a literal beside an unknown element still becomes a constant
while the unknown one keeps its slot, and `dce` collects whatever became unread. This buys no round:
the array's own fact is derived from these same element facts, so the next round's analysis learns
nothing from the rewrite.

When existing divisor facts exclude zero, folding retargets division and remainder Invokes to
private, infallible std counterparts. The ordinary call and normal successor replace the Invoke;
dead-code cleanup removes the unreachable failure path. These counterparts preserve the arithmetic
semantics; their Rust implementations panic on violated preconditions.

The same pass simplifies arithmetic and comparisons using known std contracts, even when some
arguments remain unknown. For example, multiplying an unknown integer by zero becomes a constant
store. Callees are recognized by resolved `FunctionId`, including through specialization. Rewrites
preserve wrapping integer arithmetic and observable float signed zero. Constant equality, hashing,
and dataflow joins keep the two zero representations distinct when pooling constants or sharing
bodies.

The pass also cancels redundant arithmetic negations within a block when their operands remain
unchanged. Simplification can expose further folding opportunities, and later dead-code cleanup
collects the computations and storage made unused by these rewrites.

A `condbr` on a known condition becomes a jump. A source-fallible call whose evaluation *succeeds*
becomes a store plus a jump to the normal successor, and its error edge dies; an evaluation that
actually fails is refused, so a failure the program may observe is never folded away.

**Escape rules decide whether anything folds at all.** A first version escaped every place reaching a
call, which is safe and useless — every argument place in `2 + 3` is a call argument. What matters is
how the call uses the argument. `ArgumentUse` tells it, to every pass: an argument is only *read*, is
*written*, or is *lent* to a call that returns a place, because the caller may write through that
place later. An argument that is only read does not escape, the others do, and a call's result place
is killed rather than escaped. Everything else is a whitelist; an operation with no transfer function
escapes its place operands.

**Compile-time evaluation is a separate engine** (`mir::const_eval`) with its own tight budget and
its own poisoning domain, reading *raw* bodies. Natives are the main path, not a special case: in
`fn f() -> int { 2 + 3 }` every call is a native `Num<int>` impl. Effects are trusted — a native
declaring neither `Read` nor `Write` is asserted pure and deterministic by its host, and the compiler
may run it at compile time zero, one or many times.

**Devirtualization** rides along with folding, using its analysis. An indirect dispatch whose callee
the analysis resolved is rewritten to name that callee directly — restricted to a callee read from a
`dict_entry`, because any other place may hold a *closure*, whose captured environment a bare
function operand would silently drop. A dictionary-entry fact records both the selected function and
its hidden evidence, so rewriting exposes the complete direct callable.

This covers `call`, `drop` and `clone`. All three name a callee under the same contract — a constant
function reference, or the place of a function value read by reference and never consumed — and
differ only in where that operand sits, so the operand index is selected by operation kind. Captured
evidence is inserted immediately after that operand and interpreted as the direct callee's hidden
argument prefix. The
`Value` methods are the larger population: generic code drops through a dictionary entry far more
often than it calls through one.

Generic code closes a blanket impl's dictionary over its own evidence at run time with
`build_dictionary`, as hash-collection traversal does for the `Value` impl of its optional entries.
Once inlining has bound that evidence to constants, each round first replaces such a dictionary by
the equivalent static evidence (nested closures to a fixpoint), so its entries devirtualize like
any constant dictionary's.
Static dictionary evidence records the arguments of its implementation's type parameters, with
effects erased, because captures need not determine them all: the captures of
`Iterator<MapIterator<I, A, B>>` mention only `I`.
Such a dictionary closes once its arguments are ground or its captures determine them.
A devirtualized entry that records no instantiation is specialized at the one these arguments and
the call's own types give.

Inlining can expose one last `dict_entry`/dispatch pair in the last permitted round. The
normalization that always follows the rounds devirtualizes it, so the entry is removed without
reopening the fold/specialize/inline loop.

A call keeps the type of the site that wrote it, so naming its callee, by devirtualization or by
inlining a function argument, can leave a fallible call type on a callee that cannot fail. A direct
call reaches the callee's own entry, whose conventions follow the callee's type, so after the rounds
such an `invoke` becomes a `call` typed with the callee's effects.

## Finite-domain analysis and branch simplification

Knowledge of a call's result domain is separate from knowledge of its operands. A native adapter
may guarantee a finite set of result codes; a variant type likewise guarantees its possible cases.
These facts support branch simplification for any producer, including third-party host functions,
without implying purity, termination, or ordering laws. Stronger numeric reasoning uses the known
semantics of exact standard-library functions. Comparison wrappers may therefore inline normally:
integer relational reasoning understands native Boolean predicates, semantic `Ordering` results
and their native codes, including the standard conversion between them when it remains a call.
Partial inlining must not discard an established comparison relation merely because an optimization
budget runs out.

Ordered operators dispatch to `Ord` methods. Standard `int` and `float` comparisons lower directly
to native predicates; explicit `cmp` calls remain eligible for comparison-code fusion. These
optimizations rely on known standard-library semantics, never on assumptions about user overrides.

Finite domains are flow facts, not new types or runtime representations. Every producer of these
facts must include all possible runtime outcomes: an over-approximation costs precision, but an
under-approximation can cause miscompilation by eliminating a live branch. Branches narrow their
possible outcomes; joins take their union, excluding provably unreachable edges. A decision chain
may test the complement of several cases with one equality when the domain proves those cases
exhaustive. Such rewrites must preserve the tested value and all intervening effects and cleanup;
they neither duplicate the producer nor infer additional laws about it.

The same domain can simplify a first-class Boolean result, not just a branch destination. When
both arms store to the same Boolean place and have identical cleanup and continuation, evaluate
their small comparison-only computations over the possible outcomes. A constant result becomes a
constant store; a singleton or its complement becomes an equality or its Boolean negation. Negation
uses the existing `comp_eq predicate false` representation, not a native call. This extends the
finite-domain pass alongside the existing peephole for opposite constant stores. Shared tails,
escaping intermediate results, other writes and calls are excluded; real stack restoration is
retained in its original order relative to the store.

## Specialization

A generic function is compiled once, its type parameters quantified and its trait constraints turned
into hidden dictionary parameters. Specializing it produces a private copy for one instantiation.

**Both halves are applied together, inside one edit.** Substituting the types without binding the
dictionaries, or the reverse, produces a body whose evidence says `int` while its types say `A`. That
is latent until a pass acts on it, and then unsound: folding evaluates a call at the concrete
instantiation and has nowhere type-correct to put the result. `specialize` takes both, so the
incoherent intermediate is never a `Function` and nothing can verify one.

**A call's instantiation is recorded, not recovered.** The compiler knows the mapping exactly
once, when `TypeScheme::instantiate_with_fresh_vars` allocates a fresh variable per quantifier;
`FnInstData` keeps it and `emit_mir` carries it into the `Call` operation. The verifier checks that
substituting the callee's declared signature by the recorded arguments reproduces the call's own
type. See [generic-instantiation.md](generic-instantiation.md).

### When a call site is specialized

A call site is any dispatch to a function: a `call`, or a `clone` or `drop` naming its `Value`
method with the evidence that method captured. They remain distinct operations because ownership
passes reason about clones and drops, but deciding about the callee is the same for all three.
A `clone` or `drop` is not inlined. It needs no recorded instantiation: its method takes the value
first, and the method's only quantifiers are its impl's, which all occur in that value's type, so
matching the method's signature against the operation's type recovers them exactly.

All of: the callee is statically known, has a body and is not itself a specialization; the
instantiation, recorded or recovered, is fully concrete (or empty for a callee with no
quantifiers); every evidence operand is recursively static; the linear admission preflight finds a
payoff; and the budget allows another specialization unless one is already cached.

The admission preflight recognizes local devirtualization, trivial-copy clone/drop simplification,
static-layout witness removal, binding a repeatedly invoked callback to a known function, making a
small generic body inlinable, and propagation of concrete types or evidence into a direct generic
callee. The last two matter because an apparently unchanged specialized body can enable work in
its caller or callees. Admission results are memoized per complete specialization key, including
callbacks. Callback-use summaries are shared across callers and rounds, and refreshed when a
callee's raw body is replaced by its optimized body.

Known callbacks enter the specialization key when an immutable parameter invokes them in a loop
or a directly self-recursive callee. Binding preserves the visible ABI. A captureless function is
materialized in a private place, where store forwarding exposes its direct calls to folding and
inlining. A closure built with static evidence is known by its lambda: the specialization still
receives the closure, and calls through it become direct calls to the lambda with its captures read
in place (`closure_capture`), so the lambda is specialized and inlined like any direct callee.
A call through a local cell holding such a closure is rewritten the same way; this is how an
iterator adaptor calls its callback directly once inlining has brought the adaptor into the
function that built the closure.
Unknown callbacks and closures with run-time evidence are not bound.

Callback copies have a smaller count allowance within the module generation budget, fixed from
its original body population to leave capacity for type/evidence specialization. Each callee,
type-instantiation and evidence family also has a cumulative whole-body cost allowance: the larger
of a small absolute floor and a multiple of its first source body's cost. Charge unique residual
bodies before further optimization, including cold paths and callback setup; equivalent bodies are
free. Publication and pruning renew neither allowance, and generated output cannot fund more
copies. Refusals fall back to ordinary type/evidence admission; cached bodies remain reusable.
Novel callback keys may be declined using the last admitted copy's cost before constructing a
body; admitted candidates still undergo exact cost and sharing checks. This estimate can miss a
cheaper or equivalent copy. The first source body may be raw or already optimized, depending on
publication order; its baseline stays fixed. Downstream inlining obeys its own growth limits.
Admission follows call-site visit order rather than a hotness ranking.

A caller that forwards its own quantifiers records a *variable* instantiation and is skipped —
specializing that caller is what makes its inner call sites concrete on a later round. This is the
cascade, and it needs nothing extra: an instantiation is written in the containing function's type
environment, so substituting the container rewrites it.

The callee need not be in the module being optimized. Cross-module specialization is safe for the
same reason cross-module inlining is: a dependency's revision is immutable.

### What substitution covers

Every parameter's type; the type fields of `Alloca`, `AllocaPlace`, `Call`, `Project`, `Subfield`,
`DictEntry`, `SubscriptMember`, `BuildSubscript`, `Variant`, `BuildArray`, `BuildClosure`,
`CloneClosureEnv`, `Clone` and `Drop`; the constant pool's types; effects wherever they appear; and **the instantiation
recorded on the body's own calls and closures**, which is what makes the cascade work.

Substitution interns types, and the type universe's lock is not reentrant: nothing may hold
`Type::data()` or `Type::summary()` across it.

### What specialization then removes

Substitution and binding expose these simplifications:

- **Self-calls reuse the specialization when bound callbacks are forwarded unchanged.**
  Hindley-Milner inference makes self-calls monomorphic at the caller's instantiation, but records
  no call-site instantiation, so ordinary specialization cannot redirect them. Calls changing a
  bound callback instead record the containing body's concrete instantiation, retaining type
  specialization while allowing a different callback copy. Mutual recursion is not covered.
- **An `invoke` whose operation became infallible is demoted to a plain operation** plus a jump. A
  call whose effects are a *variable* is conservatively fallible, and instantiating that variable can
  make it infallible; MIR requires the form to agree. Only this direction is possible — a plain
  `call` has no effect variables to instantiate.
- **Layout witnesses are dropped where the type is now statically sized.** `alloca` and `move` carry
  a `Value` dictionary witnessing a run-time layout; substitution is precisely what makes the layout
  static. A `move` records no type, so when its dictionary is built or closed over captures, the
  moved place's own type decides; this also covers a generic body inlined into a concrete caller.
- **Clones and drops of types that now own nothing become `memcpy` and nothing.** This retakes the
  decision `resolve_local_clone` and `resolve_local_drop` make during elaboration. The dictionary
  entries they read are then unread, and `dce` removes them.
- **Replacements of such types become moves when the displaced value is unobserved.** The source
  must be an unaliased temporary that is only initialized (by a store, copy, move or call result)
  and replaced once, so a specialized assignment matches the `move` a concrete one emits directly.

### Where specializations live

Appended to the **optimized** `MirArtifacts` past the HIR function count. A `FunctionId` names a
function in a context, and the context is `(module, artifact stage)`: past the count it is a
specialization, which exists only in the optimized stage — which is also what tells the stages apart
without a flag.

A specialization has no HIR entry, so everything outside its MIR body — script or native, return
convention, parameter passing, name — comes from `Specialization::original` through one indirection,
`CompilerSession::hir_identity_of`. The interpreter's metadata lookups all go through
`Interpreter::hir_function` for this reason.

**An ordinary monomorphization's visible signature is identical to the original's.** Binding a
dictionary parameter replaces its *uses* and leaves the parameter in place, so no metadata is
duplicated — and no HIR record describes the hidden parameters, which is what lets them go. The
later owned-argument pass may create an optimized-only ABI variant with selected visible parameters
changed to ownership transfer.

**Dead evidence is dropped from the finished module.** Ordinary type/evidence specialization
replaces every use, while an owned-ABI variant of a generated thunk may still read its positional
evidence. A final whole-module pass removes a dictionary prefix only when none of it remains live,
and removes the operands that pass it, running once after the
specialization worklist has drained so that every optimization decision above it is taken against
the signatures the optimizer has always seen. One module suffices: `specialize_call_sites` only ever
writes a specialization into a call site's callee operand, self-calls are redirected within the
same table, and a dependency's bodies name only its own specializations, which its finished
artifact keeps with their final signatures.

## Owned argument forwarding

`mir::pass::owned_arguments` removes the interprocedural `clone(x); ...; drop(x)` left when a
borrowing `Let` parameter retains a caller temporary. The `Value` laws make this equivalent to
moving `x`: the pass marks the call operand as owned, removes the caller drop, and creates a cached
callee variant whose parameter is `@arg owned`. The parameter's sole, exit-dominating ownership sink
must be either a static-layout `clone`, replaced by `move`, or a direct call to which ownership can
be forwarded. The latter carries ownership through generated trait-method thunks into specialized
bodies.

Admission is conservative. The caller operand must be a whole local allocation, unaliased at the
call, and used afterwards only by its cleanup drop in the call's block; outside a return block, no
block reachable from it may use the operand. A fallible call requires equivalent
drops on its unique normal and error successors. The callee parameter must have exactly one use,
and ordinary generic bodies with live dictionaries are not copied; their concrete specializations
are. Type-monomorphic generated thunks may be copied with their evidence prefix unchanged. Variants
are cached by `(callee, owned argument set)` and bounded independently.

This pass runs once after the specialization worklist, outside the fold/inline loop, because it
needs the completed local call graph and changes an optimized-only ABI. DCE and stack-marker cleanup
run on its results before dead-evidence removal and final verification.

The table is keyed by `(callee, instantiation, evidence, callbacks)`, with recursive static
evidence and known callback identities, so call sites with the same bindings share one body.
Identities index the *owning* module's table, which is not in general the callee's module.

**Sharing is decided three times, because a key is finer than the body it produces.** Type, effect,
evidence and callback arguments enter the key, but only surviving bindings enter the body:
effects are erased unless they changed a control-flow form, and a dictionary appears only where it
was used.

1. The key cache answers a repeated call site outright, without substituting anything.
2. A structural identity over the residual body catches a *new* key whose MIR turns out to be a
   function already created — which needs the body built to be recognized at all.
3. `share_specializations` catches the copies that were created distinct and *converged*, once
   folding and inlining resolved what separated them. It runs over the finished module, after the
   worklist drains and before the owned-ABI variants below, so those are built from the deduplicated
   set.

The identity is the same throughout: the original plus the result convention, parameters, constants
and code, with the generated name and the body's own id — the two properties of *which copy this
is* — normalized away. Inline locations are rebased into the owning module before comparison.
A digest selects candidates and a derived comparison decides, so a collision
costs a sharing and can never merge two bodies that differ. Bodies are shared within one original
and never across two, because a specialization's metadata is answered through
`Specialization::original`: two originals with identical MIR can still declare different parameter
passing or return conventions.

Merging finished bodies adds an obligation creation-time sharing does not have: the grouping repeats
until a round merges nothing, since two bodies that call two copies of one callee are equal exactly
when those copies merge.

**A specialization nothing calls is then dropped.** The optimizer keeps working on the site it made
a copy for, and may inline that copy, specialize the caller so the reference moves to a copy of it,
or redirect the call to an owned-ABI variant — each leaves a finished body nothing names. Unlike a
declared body, a specialization needs no root analysis to be shown unreachable: `specialize_call_sites`
only ever writes one into a call callee operand, self-calls are redirected inside the same table,
a dependency's bodies name only its own, already final specializations, and dictionaries name
impls rather than functions. So the declared bodies are the roots in full, and one transitive closure
answers it — transitive because a dropped body may be the only thing naming its own callees, and
without a fixpoint because liveness only shrinks. `MirArtifacts::pruned_specializations` records how
many were dropped, which the optimization report states: once the bodies are gone, nothing else can
say how much of what specialization built was thrown away.

Pruning runs **after** the owned-ABI variants and sharing **before** them, which is why they are two
passes rather than one. Sharing must precede them so the variants derive from the deduplicated set;
pruning must follow, or every body orphaned by a redirect to a variant survives.

Both compose their decision with the compaction of the table into a single rewrite, in
`specialization_table`, so no id is ever held across a renumbering. That rewrite reaches a function
wherever a body names one, including `build_closure`, which carries its function in the operation
kind where no operand walk sees it; `Function::visit_function_ids` is its read-only twin, and the two
must agree — a reference only one of them reaches is either a body kept alive by nothing or a live
reference the rewrite fails to renumber.

**Naming follows the `#impl:` convention**: a readable local name, a `#spec:` marker, and a
discriminator — `twice_it#spec:[int]`. The readable part is the callee's *local* name because every
renderer prepends the module; the canonical string that the hash fallback covers stays fully
qualified. `unique_generated_name` guards collisions.

## Inlining

Copies a callee's body into its call site. It pays twice: it removes the call, which in an
interpreter costs frame setup and argument binding, and it hands folding a body whose parameters have
become the caller's operands.

Either an ordinary `call` operation or an `invoke` terminator. The call site's block is split, the
callee's blocks and registers are renumbered and its constants merged into the caller's pool, every
exit is rewired (`return` to the continuation, `propagate_error` to the site's error successor), and
the body is bracketed with `stack_save`/`stack_restore` since the callee's `alloca`s now live in the
caller's frame. Where an argument and its parameter disagree, the argument is converted inside
that bracket: a value parameter given a place reads it, and a place parameter given a value, such as
a generic one, gets a fresh `alloca` holding it.

Refused when: the callee is not statically known, has no body, uses an unsupported result convention,
is **generic** — meaning any parameter type is not constant — belongs to a known call-graph cycle,
carries `#[inline(never)]`, contains a scoped accessor, or is over budget. Also
when the call site is on a cleanup path and the callee has error flow of its own, since copying it
there would shift its failure states by one level, and when it is on a failure path. The
annotation remains on the source HIR definition; the inliner resolves a MIR callee identity back to that definition, and specializations
inherit the policy of their original function. Conservative call-depth checks on unresolved calls
do not prevent inlining. Redundant checks at the same frame depth and checks whose reachable
calls are proven acyclic can be removed; unresolved callbacks retain protection. Native entries,
buffer storage primitives and structural field addressors cannot re-enter script code, so the proof
treats them as leaves.

**Cost is what the backend emits.** Frame bookkeeping (static slots, stack marks, static field
offsets) lowers to no instruction, so it is free, and so is a scalar argument read just before its
call, which is part of passing the argument. A failure path — code that can only end in a call
returning `never`, such as `panic` — runs at most once: a callee is judged by the cost of its other
paths, and a call on a failure path is not inlined. Growth still counts everything copied.

**A callee is judged at its final size**, the body inlining copies, so `INLINE_CALLEE_COST` is set
for what small callees cost once their own callees are inlined. A generic callee is still judged at
its generic cost, an upper bound of its concrete one.

**The growth budgets are spent by priority.** Each round first collects every site that passes the
other checks, then admits sites in a loop before the others and cheaper callees before larger ones,
with position breaking ties. In block order, a large callee early in a function would refuse the
smaller or hotter sites after it. A site in a loop runs once per iteration, so the whole function may
grow by `INLINE_LOOP_GROWTH`, and its code outside loops by `INLINE_FUNCTION_GROWTH`. Measured apart
(`cost::Growth`), what loops take cannot starve the code around them.

A dictionary parameter is *not* itself a reason to refuse: splicing binds `@extra` parameters like
any other, and a genuinely generic body is already refused for its non-constant parameter types. What
remains is a specialization, whose evidence parameters are concrete and unread.

Cross-module inlining is allowed and is where most inlinable script callees live. It is sound because
function, dictionary and subscript identities are global while constant identities are function-local
and remapped into the caller's pool.

### Source locations of inlined code

A copied operation keeps its own source location and also records the call site it was inlined
through. That call site may itself have been inlined, so each operation carries a chain of call sites,
from the innermost outward, as LLVM's `inlinedAt`. The source map and the text views link code to its
own source and to each call site, so code inlined from the standard library still links to the user's
call.

Chains are interned per module, and copied into the caller's module when inlining crosses modules, so
no module refers to another's chains.

## Common-subexpression elimination

`mir::pass::cse` has a pre-inline call pass and a post-inline operation pass.

The call pass merges statically known calls with identical call metadata and input operands; the
out-parameter is deliberately excluded from the key. For an `AddressorPlace` call it requires two
independently derived callee facts: provenance names the visible argument containing the returned
place, and repeatability proves the address computation has no external effects, does not mutate a
visible argument, and selects a stable place until structural storage changes. `buffer_slot`, whose
body is native, asserts both facts. A duplicate becomes a `memcpy` of the first returned pointer
into the second out-slot.

A `Value` call is eligible when it is direct, its effects permit compile-time evaluation, every
visible argument uses `Let`, and its concrete result implements `TrivialCopy`. Its first result is
then representation-copyable into every duplicate out-slot. A value argument is keyed by itself,
since a register never changes. The cached value depends on the contents of its place arguments'
roots and on its first result slot remaining initialized, so a write to any of those roots
invalidates it. Non-copy results remain excluded: reusing one would require
semantic cloning plus ownership and drop accounting. When the callee still has a module-table
definition, its declared parameter-passing conventions are authoritative; this prevents incomplete
generated-call metadata from hiding a mutable argument. Optimizer-created callees fall back to the
conventions retained in their call type.

A literal passed as a place, which store forwarding has not yet made a constant operand, still
denotes the same value as another occurrence. The call pass's first input walk records eligible call
sites and constant stores together. Only when an over-approximate fingerprint can repeat does it run
the conservative use proof, which accepts local `alloca` cells with exactly one constant store whose
other uses are exclusively visible `Let` arguments. Those operands are keyed by the typed constant
rather than by the fresh cell. The cells themselves are not merged: call CSE removes the duplicate
computation and ordinary storage DCE then removes the unread materialization. A second store or any
reference, projection, ownership, result-slot or control-flow use rejects the equivalence. Addressor
calls never use it because equal pointees do not make two places identical.

Availability is a forward CFG intersection, each block's entry recomputed from what its predecessors
currently send, so that the occurrence in a loop body becomes the available one once the loop's back
edge kills the one before it. An `invoke` generates a result only on its normal edge, so replacing a
later identical invoke also removes an error edge that the earlier successful call proved
unreachable. A call receiving the provenance root by mutable reference invalidates its addresses
because it may reallocate the object; structural writes and `stack_restore` invalidate them as well.
Writing a value through an addressor-produced leaf does not reallocate its containing object, which
is why `swap` can reuse `a[j]`'s address across the assignment to `a[i]`. The same write does
invalidate a cached value call that read that leaf or its containing root.

The same analysis merges loads at the start of each round: a `load` is keyed by its place and
invalidated by any write to that place's root, so `x - x` reads `x` once and folding sees one value
on both sides, and two calls reading the same argument compare equal. A loaded register outlives a
`stack_restore`; only allocating its place again, in the next iteration of a loop, invalidates it.

The members that a `ref mut` body with an `&access` parameter is built into are two functions, which
often are the same code. `mir::pass::shared_member` tells so once per module, from its raw bodies,
callees first, and optimization starts by calling the `ref` member for both. A read and a write of
one element are then calls of one function, which call CSE merges.

Call CSE runs inside each optimization round after specialization and before inlining. On
`swap#spec:[int]`, four `array_index::ref` calls become two before the accessor is copied, so the
final body has two bounds/index computations and two `buffer_slot` calls rather than four of each.

The operation pass merges repeated `subfield` and `dict_entry` operations by **dominator-based value
numbering**: a table keyed on the result type and the *canonical* operands, scoped to the dominator
tree, entered on the way down and undone on the way back up. A redundant operation is replaced when
an equivalent one dominates it. Operands are already canonical when an operation is reached, so
comparing two arbitrarily deep expressions is one key comparison and no subtree is re-walked.
Partial redundancy — a value available on some paths only — is out of reach; that needs available
expressions and lazy code motion.

It runs in normalization, so before every inlining, where it merges both the repeated dictionary
entries generic bodies start with and the `subfield` chains an earlier inlining copied into the
caller: the body the inliner prices has lost both.

The boundary is narrower than "pure". A `subfield` *derives* a place: the base's root and path with
an index appended, holding no storage of its own, so it is valid exactly where its base is. A
`dict_entry` instead materializes a function place in a fresh cell; `stack_restore` and scoped
projection boundaries therefore kill materialized entries before numbering continues. Other
classes remain out for their own reasons.

- **A memory reader** — `load`, `comp_eq`, `extract_tag` — needs an aliasing argument about the
  writes in between.
- **An owned materialized value**, `build_subscript` among them, cannot be merged at all: such a
  register must have exactly one consuming use, and merging is what gives it two.
- **`subscript_member`** materializes a function place in semantic MIR and therefore needs the same
  stack-region argument as `dict_entry` before it could be numbered. Physical lowering instead
  refines it to the ephemeral `borrow_subscript_member`.

Dominance itself is `mir::dominance`, shared with the verifier, which dominates *instructions* rather
than blocks because an invoked operation's result is anchored at the normal successor and must not
reach the error one. It therefore takes bare successor lists rather than a `Function`.

## Local cells

Storage forwarding, single-assignment forwarding and overwritten-store elimination all start by
asking how each local allocation is used. `mir::pass::local_cells` answers that once, with one
shared, fail-safe classification of direct uses; each pass then decides which uses it admits. Like
other analyses, it is rebuilt after a rewrite rather than maintained through one.

On top of it, `mir::pass::value_cells` recognizes the cells that behave as values, like rustc's
`SsaLocals`: one store or copy fills the cell whole and dominates every other use, and every other
use only observes it, including as a `let` call argument, which the callee can neither mutate nor
retain. A call's result place is not such a definition, since a scalar result is a register, and
neither is the store of a variant shell, which is the one use that consumes it. A pass may then
treat each read of such a cell as the value its definition produced. Store forwarding and
LICM consume this verdict.

## Storage forwarding

`mir::pass::copy_forward` is deliberately separate from call CSE. CSE proves that two computations
produce equal values and safely replaces the duplicate with `memcpy first → second`; it does not
prove that the two mutable result places have interchangeable identities. Forwarding supplies that
storage proof, rewrites reads of the second place to the first, and removes both the copy and the
second `alloca`.

The proof is a linear whole-function use census. Both places must be local `alloca`s in one block,
with the source allocated first. Each has exactly one whole-place write, the destination's write is
the candidate `memcpy`, and every other use is a direct immutable read. A projection, mutable call
argument, ownership transfer, independent write or other escaping use rejects the candidate.
Allocating the source first proves it outlives the destination across any `stack_restore`.

The same pass more generally retargets `producer → temporary; transfer temporary → destination` so
the producer initializes the final destination directly. Producers are `store`, `memcpy`, `move`,
`clone` and `call`; the final transfer may be `move` or, for a `TrivialCopy`, `memcpy`. The operations
are in one block, those between them may neither define nor observe the destination, the temporary
must be a local `alloca`, and its complete operand-use count must consist of exactly the producer
destination and transfer source. Contiguous transfer chains are
collapsed in one traversal rather than requiring another optimization round. When the destination is allocated after the producer, the producer cannot target it; if the
transfer is the destination's first use and only whole write, the destination becomes the temporary
itself, allocated earlier and so released no earlier. After a split, a moved iterator's collection
field is such a temporary, which clone borrowing can then redirect to its source.

Retargeting must not make a producer overwrite storage it also reads. A small place-identity model
tracks allocation/parameter roots and constant `subfield` paths, proving different roots and sibling
fields disjoint while rejecting opaque `project` provenance. A place of unknown provenance, such as
a loaded pointer, is disjoint from a local whose address never escapes: it is only read or written
in place or passed to calls returning a value. Calls and clones receive one additional exception:
a resolved native with a `TrivialCopy` result computes its owned HIR result before the MIR bridge
stores it, so its result may safely reuse an input place. This permits arithmetic writeback
such as `call add(%x, %y, %x)` without weakening the fresh-result contract for script calls.

Its cheap structural scan runs each optimization round before the inliner prices the body, and once
more before final DCE. The use analysis runs only when that scan finds a viable candidate.

## Forwarding through single-assignment cells

MIR has no φ: a value meeting a join, or leaving an inlined callee through several returns, travels
through a cell, so its reader sees `store %v to %cell; …; %x = load %cell`; inlining also leaves
copies between cells. `mir::pass::store_forward` forwards the reads of value cells defined by a
store or a copy and otherwise only observed, including as read-only `let` call arguments. Each
forwarded read sees what the definition stored: a materialized register or value parameter, a
constant, or, for a copy from another such cell, what that cell holds. A copy from a `let` parameter
passed as a place reads the parameter in place. A cell holding a non-capturing closure's function is
one too: calls through it become direct, its clone, which duplicates no environment, stores the
function, and its drop, which releases nothing, goes. So is a cell holding a closure that captures
only hidden evidence, such as a lambda using its generic function's dictionaries: calls through it
call the lambda directly, with that evidence ahead of the arguments and the closure's recorded
instantiation, so specialization and inlining reach it. Its evidence lives in an environment that
its drop releases, so the drop goes only together with the cell and the closure's construction.
A cell whose every read was forwarded is removed with its write. A read-only `let` argument keeps the cell but
does not block forwarding its other reads.

It is a canonicalizer: every later pass may assume a value is tested where it is computed, not
where a rewrite parked it. It therefore runs in each round next to storage forwarding and after the
rounds. With negation and boolean branch forwarding it also forms *boolean flow*, repeated while
the body shrinks because each of the three produces shapes another reads: negation leaves a flag
diamond that branch forwarding dissolves, which leaves a single-store cell. Boolean flow runs after
boolean materialization, so the analyses that read branch conditions, such as bounds-check
elimination, see its canonical form, and again in each final cleanup sweep, where outcome
simplification stores computed predicates.

Loads and comparisons of constant cells read the pool constant directly, preserving its
representation. Call arguments retain their original transport; forwarding does not substitute a
value for a place argument.

## Local branch forwarding

`mir::pass::branch_forward` removes a boolean storage round-trip created when one control-flow
diamond materializes `true` or `false` and its join immediately reads that slot to control a second
`condbr`. Each incoming edge already determines the second branch, so the pass redirects it to that
successor. Any `stack_restore`s preceding the read are copied onto every redirected edge; the
now-unreachable join disappears, and final DCE removes the local boolean allocation and its
constant stores.

Both forms of that read are recognized. A boolean alternative head lowers to `load`; a `comp_eq`
against a boolean literal carries the same information. Each names the slot and a polarity: a
`load` takes the *then* edge when the arm stored `true`, while a `comp_eq` takes it when the arm
stored the pattern it compares against.

An arm may also store a computed boolean: it cannot pick an edge itself, so it ends in a `condbr`
on the value it stored, which is the join's read and branch run on that arm alone. A call
producing the boolean defines a register, which its arm stores, so it follows the same rule.

The proof is a linear use and predecessor census and deliberately narrower than general jump
threading. The slot must be a local boolean `alloca`; its only uses must be a boolean store per
incoming predecessor and the final read; every predecessor must jump unconditionally
to the join, or reach it along an `invoke`'s normal edge; and the join may contain only `stack_restore`s besides that read. Other operations,
additional uses, unknown stores and self-edges all refuse the rewrite.

The same pass forwards a local variant, including one owning managed payloads, whose whole-place
definitions store statically tagged shells. Multiple tag reads may feed `switch_variant`, either
directly from the place or through an immediately preceding load. A forward analysis tracks known
tags through joins; drops, clears and re-executed allocations reset that knowledge. Constructor
paths with known tags jump directly to the selected case, retaining payload storage and replaying
intervening stack restores. The join may also end other locals' lifetimes before its tag test, as
an inlined callee's epilogue does after building its variant result: each redirected path replays
those drops too, so each path still runs the cleanup once, at the same point. A stack marker taken
last in the join, by a spliced destructor, moves to the one consumer that restores it, since only
the tag test separates the two. A path may leave its constructor along an `invoke`'s normal edge, as
an inlined iterator's `next` does when a fallible callback computes the payload after `Some` is
stored: only that edge is redirected, and the call and its error edge stay. A switch whose tag is already known within its own block becomes a
direct jump even when other work precedes the tag read; that work remains in place. The variant
place must not escape, and other whole-place uses still block forwarding. Payload ownership
operations remain intact; aggregate scalar replacement is a separate rule.
Place CSE runs after a successful rewrite so identical payload projections share one address
calculation.

A one-case tag test, `comp_eq (extract_tag v) C`, is instead reduced to the boolean rule. A local
`TrivialCopy` variant written only by whole stores of tagged shells holds, at every read, the tag of
the last store, since payload writes cannot change it. Pairing each store with a store of the
literal `tag == C` into a boolean cell keeps that cell equal to the test everywhere, so the test
becomes a load of it, with no path proof. The arms then store literal flags, the shape boolean
forwarding, materialization and finite-domain simplification already consume, and the unread
variant is collected as a discarded result.

The proof stays local and linear rather than a general scalar-replacement analysis. Structural gates
restrict type-property queries to allocations that receive at least two tagged shells and count
uses only for tag-extraction results.

## Boolean condition forwarding

`mir::pass::negation` tests a boolean where it is computed rather than where lowering last stored
it. Folding a `not` leaves `comp_eq value false`, and a predicate reaching a branch commonly
travels through a local cell first, so a negated condition arrives as a comparison, a store, a cell
and a load in front of the `condbr` that wanted the original.

The pass walks a boolean back to the register that computes it, counting the negations on the way,
and rewrites the consumer to name that register: a `condbr` swaps its targets when the count is
odd, and a `comp_eq` against a boolean flips the literal it tests. It removes nothing itself — the
chain becomes unread, and the dead-representation cleanup shared with tail merging collects the
cell, its store, its load and any comparison left over. `if not (x < y) { .. }` loses the negation
entirely: the branch tests the ordering comparison with its arms swapped.

**Cost.** The pass is skipped outright unless the body contains a comparison — every negation is
one, so a body without one has nothing to forward, while a body with a branch would otherwise pay
for a definition map, a use census and a dominator tree to discover that. The census and the
dominator tree are built only on the first walk that reaches a cell, so a condition the branch can
already test directly asks for neither.

Two rules carry the proof. **A register is immutable**, so stepping from a comparison to its
scrutinee needs no reasoning about what happens in between. **A cell is not**, so a cell may be
stepped through only when it is a local `alloca` whose single write is one `store` of a register,
whose every other use is a direct read, and whose write dominates the read being resolved; any
other use, including a call argument or a terminator operand, disqualifies it entirely. A literal
flag is not this pass's shape but `branch_forward`'s, proved there against the arms that store it.

Every value the walk reaches must have type `bool`. A boolean pattern does not establish that the
scrutinee itself is a `bool`: a generic value may have a boolean representation. The pass checks
the type before stepping through a comparison or replacing one with a load. The walk keeps the
last *materialized* boolean it passed, since a branch condition must be materialized; it therefore
stops short of a negation whose operand is a place, such as the `not` of a short-circuit `and`,
which would need its own proof that the place is unwritten between the two sites.

A Boolean comparison used only to branch can instead read the Boolean and select the branch's
polarity. This also covers native predicate results held in storage, preserving the read's timing.

## String construction and accumulation rewrites

`mir::pass::string_accumulate` replaces equality against a freshly materialized literal string
with `comp_eq` against its `StaticStr` pattern data, removing construction and drop. It resolves
the concrete `Value<string>::eq` implementation and accepts the literal on either side. The
fresh local string must have exactly three uses: construction, equality and drop, in that order
in one block; aliases, escapes and additional uses prevent the rewrite. The comparison stays at
the original equality site, preserving the other operand's read timing and intervening effects.
The pattern embeds immutable text rather than borrowing its temporary cell, and preserves the
equality call's Boolean result register. Ordinary dead-storage cleanup removes unused cells.

The named std contract is that `Value<string>::eq(value, string_from_static(text))` agrees with
`comp_eq value text`, symmetrically. Construction and pattern data preserve NFC normalization,
and neither equality nor the temporary's construction/drop has source-visible effects. This
contract is recorded beside native equality and both interpreter and Wasm pattern comparisons.
Removing the allocation follows the same runtime resource-failure policy as static-append fusion.

A constructively reified string initially has the general-purpose shape
`string_from_static(text, temporary)`, followed by whatever consumes the owned result. When its
only consumer appends it to a builder and then drops it, `mir::pass::string_accumulate` retargets
`string_push_str(builder, temporary)` to `string_push_static_str(builder, text)` and removes both
the construction and drop. The proof requires fresh local `StaticStr` and `string` storage, exactly
those three uses of the owned temporary, and one block in construction-before-append-before-drop
order. If the temporary escapes or participates in control flow, the pass declines the rewrite and
leaves its fresh-string semantics explicit.

`mir::pass::string_accumulate` removes the growing-prefix copy in a self-prefixed formatted-string
assignment such as `out = f"{out}{suffix}"`. Lowering ordinarily constructs an empty string, renders
the complete old `out` into it, finishes the formatted value in a temporary, drops `out`, and moves
the temporary back. In a loop this copies the complete prefix on every iteration. The pass instead
moves `out` into the builder, leaves the suffix construction in place, and moves the builder back at
the original assignment commit point. Copy-on-write snapshots still detach on the next mutation.

This is the optimizer's first rewrite that relies on the semantics of named standard-library
operations rather than only on MIR structure. Its correctness contract is that
`string_from_static("")` produces the empty string; the concrete `Value<string>::to_string`
produces an equivalent string value; pushing that value onto an empty string is semantically the
identity; and that both appenders, `string_push_str` and `string_push_static_str`, preserve append
order, value semantics and NFC normalization. All of them have an empty source-effect row. The
proof does **not** rely on strings being implemented with `Rc`; copy-on-write buffer reuse is the
performance consequence, not part of the semantic equivalence. The corresponding maintenance
warning lives beside `String::push_str` in `src/std/string.rs`.

The matcher is deliberately exact. The accumulator, builder and assignment temporaries must be
local string `alloca`s in one block; the old accumulator must be the first builder component and
have no further use before replacement; every builder use must be a direct call to one of the two
appenders; and the construction must end in the emitter's ordinary move/drop/drop/move assignment
tail. Keeping the proof in one block also excludes a catchable source failure, which MIR would
represent as an `invoke` terminator. A linear definition/use census identifies the uses, and final DCE removes the
empty-builder, rendered-prefix and assignment scaffolding orphaned by the rewrite.

## Bounds-check elimination

`mir::pass::bounds_check` removes either checked shape left after the optimization rounds when
relational analysis proves the resolved offset lies in `0..len`. A post-inline
`array_resolve_index(index, len)` becomes a representation copy when that offset is exactly `index`,
or the ordinary `Num<int>::add(len, index)` call when a proved negative index resolves to
`len + index`. A whole `array_index(array, index)` that the inliner left generic or oversized is
retargeted to std's internal `array_offset_unchecked`; the negative case first reads the array length
and materializes that normalized offset. The out-place and generic instantiation are unchanged,
while the call-site effect row comes from the unchecked callee. If either checked call was an
`invoke`, its failure edge is unreachable and becomes a jump to the normal successor; the pass
removes stranded blocks and DCE collects dead panic storage and cleanup. The pass runs after
boolean flow has been canonicalized, so an inlined guard reaches it as a `condbr` on the comparison
itself rather than on a flag stored in the comparison's arms, which the analysis could not relate.

The retained guard uses the internal `array_offset_in_bounds(offset, len)` predicate, lowered to
one unsigned comparison in Wasm. Its nonnegative array-length precondition makes success equivalent
to `0 <= offset < len`; analysis retains both facts. Failure is a disjunction and only refines a
signed bound when the other failure case is already ruled out. Signed-index normalization and the
original index in failure messages are unchanged.

The proof is a forward value-version analysis over affine integer forms and predicates. Because
`int` wraps, only an equality is reduced to a difference: an order keeps both sides, since
`x + 1 < x` holds at the maximum. An offset crosses an order only where it cannot wrap, as a
non-positive offset from a non-negative value, which is how `len + i < len` follows from `i < 0`. Direct,
known standard-library calls supply their documented arithmetic, comparison, range and array-length
semantics. `BuildArray` defines its destination's `len` field as its literal operand count even when
the element values are unknown; a constant access or matching constant-bounded loop can therefore
use the local shape fact. A successful checked access refines its normal edge. For a whole signed
`array_index`, a non-negative source index can be used directly only when `0 <= index < len` is
proved. A negative source index instead requires the actual wrapped form `len + index` to be proved
in that range; the emitted addition is the same known std operation the affine analysis modeled.
A canonical range loop starting at a non-negative constant has the invariant `start <= end ⇒ 0 <=
cursor`. A `next` call keeps it by its known semantics. An inlined `next` is recognized structurally:
the invariant is assumed, and each write of the cursor must be shown to keep it, or the induction is
dropped. An edge whose condition contradicts what is known, or that follows a call returning
`never`, is dead: nothing flows along it, and the pass turns a branch with a dead edge into a jump.
That is how an inlined check, and an inlined range step's direction test, disappear.
Place contents receive fresh symbols after writes and distinct incoming values receive join symbols,
so a predicate cannot silently survive mutation. A join symbol inherits the value both edges agree on,
as when each path into the join copies the same cursor. Registers that name places are structural
SSA facts kept outside the flow state.

Only functions containing a relevant known call, a call returning `never` or a range iterator are
admitted. Induction recognition locally interprets a loop's construction block, then one reverse-postorder-prioritized fixed point computes
the proof; replay performs the rewrite. Refusing a proof retains the original check. The pass runs
after the rounds' final normalization because inlining may expose `array_resolve_index` and may
leave a whole `array_index`, and immediately before DCE because removing either error edge strands
cleanup.

### Range-check hoisting

A check the proof leaves in a range loop, such as `a[j]` for `j in lo..hi` with nothing tying `hi`
to `len(a)`, repeats on every iteration a question the loop's bounds decide once: the indices
`base + cursor` form one run of consecutive integers. `mir::pass::loop_checks` asks it once, by
invoking std's `array_loop_indices_check` in the loop's preheader, and turns the in-loop check into
a jump; the negative-index fixup stays, since a valid run may mix signs. A failing guard raises the
error the first failing iteration of its access would, before the loop runs, and there is no checked
copy of the loop. A loop with several guarded accesses runs them in turn, so the error reported may
belong to an access that would have failed later than another; the rule allows it.
This relies on the language rule that a loop certain to fail with an index error may raise it before
running its iterations (book, *Arrays, Ranges, and Iteration*), in the spirit of Ada's permission to
raise a failing check early.

Certainty is what the stage proves. The iterator must be one only its construction and its own
`next` write, built before the loop and advanced only in it, so that std guarantees each yielded
value lies in the range. The check must dominate every back edge, and once the iterator has advanced
the loop may leave only through error edges, which excludes `break`, `return` and `continue` before
the access. Nothing in the loop may write the environment; reads and failures are allowed, as a
skipped read is unobservable and an earlier failure is one the rule lets the index error replace.
The base, the length and the range bounds must be available unchanged before the loop: held by live
storage there, rebuilt by projecting a field again, or recomputed as the integer operation the loop
performs on invariant operands, as `y * width` in a loop over `x`. The guard's failure runs the
cleanup the in-loop check ran, without restoring markers the loop saved.

## Loop-invariant calls and memory reads

`mir::pass::licm` moves an invariant direct call from a natural loop into its unique unconditional
preheader. The call must have an empty effect row, excluding source-level failure, reads and writes.
Motion into a path on which the source call might not execute additionally requires a proof that the
callee returns: purity alone does not make a call safe to move out of a zero-trip loop. This
termination proof is generic callee metadata rather than an arithmetic or function-name condition
owned by LICM.

LICM runs after the passes that remove stores and copies, as LLVM runs it after DSE and MemCpyOpt:
each removed write or copy can make a read invariant. An iterator holding a clone of its array reads
the length from its own storage, which the loop writes through the cursor; once the clone is
borrowed, it reads the unchanged source instead.

`mir::pass::will_return` derives that metadata once from raw MIR and caches it with the module's
artifacts. Its initial proof is intentionally small: a script body is proved only when its reachable
CFG is acyclic and every operation it may invoke names another proved callee. Recursive components,
indirect calls and dynamically resumed or cloned code remain unknown; native functions are proved
by the host-function termination contract. A proof remains true across semantics-preserving MIR
rewrites. Optimization may make an unknown body newly provable, but retaining the conservative raw
answer merely declines an optimization and avoids invalidation inside the per-function pipeline.

The initial proof is deliberately conservative. Every visible argument must use the `Let`
convention. A place argument's definition must dominate the preheader and its storage root must not
be written anywhere in the loop, unless it is a value cell defined in the loop by a value available
before it, such as a unit argument's constant; that definition then moves with the call. A value
argument must be a constant or defined outside the loop, such as by a read hoisted first. The call
must use the value-result convention, have no owned arguments, and return a concrete `TrivialCopy`
value. A call defining its result register needs nothing more. Any other result, such as an
aggregate, goes to a whole static local allocation with no other writer, none of whose uses may
escape the loop. These conditions are generic over all direct callees satisfying the effect
contract; they are implementation limits that can be relaxed independently if a concrete workload
justifies it.

The existing call is relocated rather than copied, and a loop-local result allocation moves with
it, so the pass never grows MIR. Stack regions constrain the insertion point: the moved allocation
and call are placed before any outside-loop `stack_save` whose marker is restored in the loop. If
that marker predates the preheader, there is no safe point and the candidate is retained. This keeps
the result alive across every iteration.

Memory reads use the same loops and preheaders. A concrete `TrivialCopy` `Load` may move, as may a
semantic `Memcpy` into a whole static copyable local with one writer and no use outside the loop.
Static product projections move with the read; variant payloads, dynamic addresses and layout
witnesses are excluded. The source must be an initialized `Let` parameter or a whole local fully
initialized in the straight-line preheader, making zero-trip reads safe. Shared clone-borrow and
stack-region proofs reject mutation, escaping aliases and restores that invalidate source storage.
Moved destinations follow the marker-aware insertion rule above; overlapping projection plans are
retained. A `Load` defines only a value, so it moves as early in the preheader as its source allows,
ahead of the markers a call's storage must precede. A read a callee made through a place argument
is covered once it is the caller's own `load`; see [Scalar call arguments](#scalar-call-arguments).

Natural loops come from dominance backedges. Reads are planned together, preferring the outermost
eligible loop; calls move iteratively from inner to outer. CFG, dominance and loops are shared
because motion preserves edges; operation-dependent call facts are rebuilt after each move.
Syntactic filters reject acyclic bodies and impossible candidates before expensive analysis. Read
analysis caches root uses, preheader writes and loop restores, deriving place roots only when
storage must move.

## Scalar call arguments

The ABI passes a read-only argument of a concrete scalar type by value, unless it is the base of a
returned place, and semantic MIR does too (see `doc/mir-ir.md`), so every pass sees the read the
callee would make through a place as a `load` of the caller. Load CSE reads a place read twice once:
two calls taking the same argument compare equal, and folding's identities see `x - x` as one value
on both sides. Store forwarding turns the load of a known cell into the constant itself, so a
literal argument needs no cell, and LICM hoists a load the loop does not change. An array loop thus
reads the array's `start` once, where the read sat inside an addition that also took the cursor. A
repeatable addressor, such as an array element access, takes its storage mutably only to address
into it, so it does not invalidate earlier loads: a second loop over an array reads the length
loaded before the first.

The passes read through values: folding and the integer relations take a value argument's fact as
they take a place's, folding follows a negation through the value loaded from its result, LICM
admits a value defined outside the loop, and dead-call removal releases a load whose value only a
removed call read, and ignores an unread load of a removed call's result. A value parameter takes
facts and forwarding as a register does. Physical lowering keeps a value
where the callee's entry takes the argument directly, as the ABI does. Where the entry takes it
through a pointer, such as a generic parameter or a stored callable, it passes a value loaded right
before the call as the place it was loaded from, and stores any other value into a frame slot of its
own.

Callee parameters of a concrete scalar type are values too (see `doc/mir-ir.md`); inlining
converts where an argument and its parameter disagree. Results still use places.

## Drops of absent storage

A semantic `drop` does nothing on absent storage (see `mir-uninit-tracking.md`). Lowering relies on
that: a scope registers its locals' drops when it opens, so a failure path can drop a local nothing
has initialized yet, and inlining carries such drops into callers. Normalization exposes more: a
merged call no longer writes its result place, a borrowed clone no longer initializes its
destination, and folding or place merging lets the analysis prove more storage absent. Physical
drop elaboration removes all of them, but too late for the semantic passes that expand a drop into
its destructor, such as the managed split, which would read the tag of a variant never built and
refuse.

`mir::pass::absent_drop` therefore removes, during normalization, every drop whose storage is absent
on all paths reaching it, by the same initialization analysis as drop elaboration
(`mir::initialization`). It differs on one point: in semantic MIR, a failed operation may leave
what it writes partly built, such as a callee's result whose shell it stored before failing, so
those places are only maybe live on an error edge. Physical lowering is what makes a failing callee
clear its result. Since most normalizing passes can expose such drops, the pass runs in the
normalization fixpoint after them, just before the managed split that needs it.

## Dead code elimination

Deliberately narrow, and intra-function only.

- An unused result chain of concrete `int`, `float` or `bool` calls goes when the known-callee
  table explicitly classifies every call as total, deterministic and speculatable, and its inferred
  effects are empty. Another direct call may use the same worklist only when it names a
  module-table script body whose raw MIR proves it returns, has no hidden evidence inputs, and
  every authoritative visible input convention is `Let`; its concrete result must also be
  `TrivialCopy`. These restrictions exclude mutation through an argument and a managed result's
  ownership lifetime. Purity alone is insufficient: a pure user function may diverge, and
  removing its unused call would make a formerly non-terminating program return.
- An `alloca` goes only when *every* use of it is the destination of a pool-constant `store`,
  together with those stores. The wider cleanup, entered after tail merging or condition
  forwarding, also admits a register whose defining operation requires no consuming use. Constants are trivially copyable; the explicit result
  contract excludes variants and owning closure construction. Thus no owned register loses its
  consuming use — the trap a wider rule hits first. The extra producer census is paid only when one
  of those rewrites actually fired.
- An unread `dict_entry` or `subfield` goes. Both derive places without side effects or owned
  results, so deleting one discharges no obligation. A linear use-count worklist handles nested
  `subfield` chains: removing an unread leaf can make its base derivation unread. An unread
  `build_dictionary` or `build_subscript_evidence` goes too: it closes a definition over borrowed
  evidence, and a backend releases only what a body still builds. Specialization and inlining
  strand one when the layout witnesses it fed become static.
- A `build_array` destination (or a bare function constant slot) used only by its cleanup is removed
  together with every matching drop. Treating construction and cleanup as one dead lifetime avoids
  both leaking a constructed resource and dropping uninitialized storage; arbitrary resource
  producers remain outside this deliberately narrow rule.
- A semantic `clone` destination used only by its matching cleanup is removed by the same complete
  lifetime rule. An exact local clone/drop pair within one block may also go when no operation can
  observe or retain an alias to that allocation, even if a later lifetime reuses the cell. This is
  justified by the `Value` law that cloning and then ending ownership of the unused clone has no
  observable language-level effect; it does not grant general pure-call DCE.
- A properly nested same-block `stack_save`/`stack_restore` pair with one restore goes when no
  surviving operation inside may leave current-frame storage allocated. The paired rule runs after
  the other removals, so storage cleanup can make a region empty first.
- An unread `stack_save` goes independently: taking a snapshot does not allocate or reclaim
  storage. Any surviving restore reads its marker and prevents this removal. Trivial-result DCE
  collects snapshots stranded by stack canonicalization and final control-flow cleanup.

Constants left unreferenced are pruned from the pool, explicitly, since that renumbers every
`ConstantId`.

### Dead loops

A loop goes when it terminates and leaving it changes nothing anything reads: its preheader then
jumps directly to the loop's single exit. Its operations may only compute, allocate, mark the stack,
call what the call rule above removes, and write `TrivialCopy` locals that nothing outside the loop
reads. No register it defines may be used outside it, and it may not return, fail or yield.

Termination comes from the sandbox contract (see
[runtime-sandboxing.md](runtime-sandboxing.md)): every cycle of untrusted code crosses a fuel
check, so a loop without one is trusted code, which must terminate. A loop with a fuel check is
kept, as it may not terminate. Deleting a loop that runs forever would make a non-terminating
execution return.

Only the physical stage runs this rule. There it removes the loop over trivial elements a
specialized array drop is left with once the element take is gone: std's drop counts its elements
down in a local, not in the array's length.

## Tail merging

`mir::pass::tail_merge` simplifies shared control-flow tails after ordinary DCE has removed dead
lowering scaffolding. Its main rule merges alpha-equivalent *regions*: a block together with the
blocks it dominates. Two regions are compared by pairing their blocks along their edges; operation
kinds and operands defined outside the regions must agree, an edge leaving the regions must reach
the same block on both sides, and results defined inside are compared by definition order across
the whole region rather than by their function-wide `ValueId`. Source spans do not participate. The
representative's span remains, as when any other optimization keeps one of two redundant
computations. Both roots must also have the same number of source failures in flight: a region
that never reaches a terminal, such as a loop, would otherwise not tell a copy on an error edge
from one on the normal path, and merging them would join normal and error flow.

Regions rather than blocks make the rule independent of what earlier passes did across blocks: CSE
leaves a place computed in one block and used in the next, and an `invoke` defines a result its
normal edge reads, so either copy is equivalent only as a whole. Dominance is what makes the whole
well defined: every use of a result is dominated by its definition, so no result of a discarded
region is read outside it, and redirecting the edges entering one root to the other only adds paths
through the representative.

The table owns only a 64-bit fingerprint of each block and its id; a region's successors are
fingerprinted by presence only, and a matching fingerprint is checked by the region comparison
before any edge is redirected. Operation metadata and operand lists are never cloned into keys,
and the editable body is opened only after a duplicate, equal-target branch, or foldable empty
exit was found.

Blocks are visited backwards so already-equivalent forward successors share a representative in
their predecessors' keys, and what the two regions share is compared by identity. Unreachable
blocks are excluded: they have no useful dominance relationship with a reachable candidate and
therefore cannot safely serve as its representative.

Every edge to a duplicate is redirected to the representative. A `condbr` or `switch_variant`
whose targets thereby all become equal becomes a `goto`, after which unreachable-block and
single-predecessor cleanup remove the duplicate structure.

Independently, an empty block holds nothing to execute, so its terminator folds into the edges
reaching it — without copying an operation, since there is none. How far that goes depends on the
terminator, and the asymmetry is the IR's, not a choice. A `goto` is folded into *every* predecessor
edge whatever its kind, because an edge names a block and forwarding only changes which one; chains
of them resolve in a single scan, with the block count bounding the walk so a cycle of empty jumps
is left alone. A terminal — `ret`, `propagate_error`, `effect_violation` or
`failure_during_cleanup` — can
only replace a predecessor's own `goto`: a `condbr` or `invoke` edge must name a block and has
nowhere to put a terminal instead. That is why an `invoke`'s continuation survives as a block even
when it does nothing but return.

Merging a tail or collapsing a branch can make its predicate or tag dead. Only in that case does the
driver run a small cleanup fixed point: unread `comp_eq`, `load`, and `extract_tag` results;
explicitly total/speculatable calls; and their local storage lifetimes. Folding only an empty exit
cannot make a value dead and does not buy that cleanup. Unchanged bodies pay neither the fixed point
nor a second storage-DCE scan. A narrower trivial-result cleanup runs once after stack
canonicalization to collect unread snapshots even without a branch rewrite; successful branch
rewrites already repeat that cleanup as part of their fixed point.

## Redundant stack markers

A stack marker is the interpreter's allocation frontier at the point it was taken, and only an
`alloca` moves that frontier. `mir::pass::stack_region` runs over the settled body, after DCE has
emptied every bracket it can, and removes the two consequences: a `stack_save` taken where a live marker already holds the frontier
records the same value, so it is replaced by that marker; and a `stack_restore` to a frontier
already current reclaims nothing. Nesting is what creates them — inlining brackets every spliced
body, and a body spliced directly inside another's bracket takes its mark at the same frontier.

The analysis is a forward fixpoint over the set of markers known equal to the frontier, intersected
at joins, cleared by anything that may leave frame storage. It shares that predicate with `dce` so
the two cannot disagree about what grows a frame. A `yield` clears it too: the physical interpreter
resumes on the same frontier, but a backend retaining suspension frames, such as Wasm, resumes on
its own and cannot restore a mark taken before the suspension.

One sweep is idempotent: a restore is redundant when the frontier holds any marker equal to its own
after this sweep's substitutions, since substituted markers are equal integers. Rewrites in the
final cleanup loop can still concatenate arms' restores, so a repeated sweep of that loop
canonicalizes again before tail merging.

It runs *before* tail merging, and the order matters in one direction only: canonicalization
**creates** the alpha-equivalence tail merging looks for. Two mutually exclusive arms which restore
duplicate markers of the same frontier are the same block only once both name the surviving marker;
merging first compares them while they still differ by a register name and concludes, wrongly, that
they are distinct.

**A bracket that reclaims real storage is never removed**, and the distinction is not caution. Such
a bracket is where a live range ends, which is what a backend's stack-slot allocator needs to prove
two slots may share a frame offset — the same information LLVM carries as `lifetime.start` and
`lifetime.end`. Deleting one would buy two interpreter dispatches at the price of a larger native
frame, trading a real cost in the backend for a saving that exists only in the boxed interpreter.
What this pass removes is a *duplicate* mark and a restore that pops nothing, neither of which tells
a backend anything the surviving marker does not; peak cell use is unchanged.

## Dynamic profiling

`mir::profile` counts every operation and terminator executed by either MIR interpreter. It
provides totals, per-function counts and per-type counts where an operation carries a concrete type;
calls are split into direct and indirect dispatch. Instruction identities reuse the Strum-generated
discriminants of `OperationKind` and `TerminatorKind`, so the profiler does not maintain a second IR
enumeration.

`make profile-mir` compares raw and optimized MIR over the canonical runtime workloads without
Valgrind; `WORKLOADS="fibonacci sieve"` selects a subset. The native profiler and Gungraun share
workload compilation and scalar benchmark entries through `benches/runtime_workloads.rs`. Each
entry passes its source-defined canonical inputs through `std::black_box` so they remain opaque to
evaluation, and returns a fixed scalar checksum. The same entries are used by generated-Wasm
profiling. Each row includes its signed delta and percentage change; a count introduced from a zero
baseline is marked `new`. Peak cells is a high-water mark within one run, while the corpus summary
sums the workloads' paired peaks to make their improvements additive; that sum is a comparison
score, not simultaneous memory use.
When standard output is a terminal, decreases are green, increases red and unchanged values dimmed;
headings and totals are emphasized. Redirected output is always plain, and `NO_COLOR` disables color
explicitly.

`make profile-physical-mir` (the same runner with `--physical`) compares expanded physical MIR with
post-expansion optimization, keeping its optimized semantic input fixed. It supports the same
`WORKLOADS` selection and reports dynamic instructions, peak allocation cells, and static operation
counts over the prepared module dependency closure. Static counts include uncalled bodies and
helpers and operations inside `Invoke`, but exclude terminators. Allocation cells are not bytes and
are not directly comparable to boxed environment cells.
Neither count is a substitute for timing or a native instruction benchmark.

The report orders instructions by broad cost shape — semantic/callee-dependent, size-dependent,
fixed storage, addressing/evidence, scalar/control, then interpreter scaffolding — but assigns no
weights. Native-call cost is callee-dependent and representation-copy cost is type-dependent, so a
single synthetic MIR score would assert backend costs the interpreter cannot establish.

## Local product scalar replacement

Before expansion, `mir::pass::scalar_replace` splits local `TrivialCopy` tuples and records,
including named and nested products, into independent field places. Static projections share
the same field; literal stores, copies between eligible products and clears become fieldwise
operations.
Whole-value reads, escaping aggregate addresses, dynamic projections, managed products and native
`TrivialCopy` opt-ins retain their storage in this run. An opt-in guarantees copying the whole
representation, not its fields independently. Field allocations keep the original lifetime boundary.
The pass runs on final bodies after float speculation, preserving the aggregate structure used by
semantic range analysis and inlining; unoptimized physical preparation skips it. A bounded
shape-expansion budget prevents deeply nested products from causing excessive compilation growth,
independently of byte size. Existing forwarding and cleanup then simplify the fields and let scalar
backends keep them in locals.

A separate run of the same module, during semantic optimization (the managed split in the pipeline
above), splits local products owning managed fields, after clone borrowing, so that each field's
lifetime becomes a local of its own: an iterator over two arrays then borrows each array and keeps
each cursor in a local. Such a product is dropped whole only through its structural destructor,
which is spliced first, as physical drop elaboration does for a partially initialized product; its
field drops remain initialization-aware. Inline variants split into a tag place and independent
payload places, including when nested in products. A nested product cloned as a whole, such as a
record element copied into `Some`, stays one place, so that clone borrowing sees its whole
lifetime; which products stay whole is decided by type, from such clones. The pass expands
structural cleanup, removes the dead storage and stack brackets the spliced destructor leaves,
forwards known-tag branches and retries splitting until the independent fields can be proved safe. Without that cleanup, a
destructor taken from a run-time dictionary, as for an `Option` built by a generic adaptor, leaves
work in front of the tag test that branch forwarding cannot bypass. If a
root becomes ineligible after expansion, it restarts from the original body excluding that root,
so rejected roots do not retain speculative cleanup expansion.

Payload reads must be definitely initialized without relying on a remaining tag test. Managed
payloads must also have no live ownership at a shell store, a stack restore that releases their
storage, or a function exit. Shell stores clear the separate payload places in managed mode.
Initialization queries that would observe aggregate or payload state retain the original storage;
whole-value uses and escaping addresses likewise prevent splitting. A field holding a function may
be called through: the call reads it in place. An inlined adaptor consumed by a loop therefore splits
into its collection, cursor and callback, so the collection borrows its source and the callback,
once forwarded, is called directly. Initialization through an
`invoke` result remains conservative because it occurs only on the normal edge. Storage forwarding,
clone borrowing and terminal moves then run again on what the split exposed. LLVM similarly runs
SROA before the passes that remove copies and move code.

## Post-expansion optimization

Physical MIR reuses shared folding, CSE, inlining, storage and single-store value forwarding,
dead-code elimination (unread storage, discarded `TrivialCopy` results, unused calls known to
be total, and dead loops), control-flow, and stack-region cleanup passes. Physical expansion introduces further single-store
cells in generated helpers. It is scheduled as the semantic stage is: callees before their
callers, and within each body, shrinking passes run to a fixpoint between inlining steps, so the
inliner prices settled bodies and copies finished ones. Stage-specific callee lookup reads the
module's finished or raw and its dependencies' optimized semantic bodies for semantic
optimization, module-local physical bodies and helpers for physical optimization. Foreign
physical bodies remain opaque. Generic specialization and constructive semantic reification do not run on
physical bodies; arithmetic/boolean identities and constant integer arithmetic need no script
evaluation. Both stages fold constant wrapping integer addition, subtraction, multiplication and
negation directly, without invoking the boxed constant evaluator.
Physical inlining targets newly expanded helpers and primitive implementations, not another round
of source-function inlining after the semantic stage has spent its growth budget.

Address analysis preserves logical member identities and is conservative where it cannot prove an
exact place. Equal byte offsets alone do not establish identity or disjointness. Derived catalogs
are rebuilt and physical verification runs before the optimized artifact is published or cached.
`CompilerSession::set_physical_mir_optimization` selects expanded or optimized physical artifacts
independently of the semantic MIR setting; the expanded comparison stage is built only on request.

### Float speculation

Expansion of optimized bodies first runs `mir::pass::float_speculation`. A tree of saturating float
`+`, `-`, `*` and negation, with at least two overflowing operations, is computed without saturation
in the compiler-internal `raw_float` type and its root checked once; the original tree runs when it
is not finite. Non-finiteness is sticky through these operations, so a finite root proves every
saturation was the identity. Division is excluded, since `finite / inf` is a finite zero. The
module documentation states the tree conditions and the soundness argument.

Only final bodies are rewritten: semantic MIR, which callers inline, keeps the saturating trees, so
an inlined callee's tree joins its caller's. Unoptimized expansion skips the pass, so differential
execution compares both. Every `raw_float` operation is total, so shared passes treat them as
ordinary pure calls. The Wasm backend emits them as bare `f64` instructions and drops the conversion's
fallback where the check provably guards it.

**Decisions not to revisit.** The pass once ran in semantic MIR, but callers then inlined an already
speculated body and speculated its slow path again. The raw operations read their `float` input
values directly, through the refinement in `doc/mir-ir.md`: a separate widening operation was
shared by CSE and kept the fast path off the Wasm stack. Merging the check and the conversion into
one operation has no cheap MIR encoding: a mutable output must already be initialized, an optional
result lives in memory on Wasm, and an `invoke` error edge may not rejoin. The backend's elision
instead saves about 5% of the bytes of float-bound code. One check per block rather than per tree
was not pursued, since it would not remove the duplicated slow paths.

**Result and open question.** On `float_kernel` execution drops by 57%. The cost is compile time
and bytes: each tree's slow path is duplicated, bounded only by the operation minimum and not by a
growth budget. That should be priced with code growth globally.

## Budgets

All in `mir::pass::budget`, where their values are defined. A budget change is a user-visible
change: the optimization report cites the inlining limits by name.

| budget | bounds |
|---|---|
| `CALL_DEPTH_PROOF_WORK`, `CALL_DEPTH_PROOF_DEPTH` | work and traversal depth per call-depth proof |
| `MAX_ROUNDS` | the driver's outer loop |
| `INLINE_CALLEE_COST` | the largest hot cost of a callee inlining will copy |
| `INLINE_FUNCTION_GROWTH` | growth of the code outside loops, from *before* optimization |
| `INLINE_LOOP_GROWTH` | growth of the whole function |
| `REIFIED_STRING_BYTES` | immutable text embedded by one constructive string result |
| `specialization_limit` | specializations per module, against the cascade |
| `owned_argument_variant_limit` | ownership-taking ABI variants per module |

Inlining budgets are per function; generated-variant budgets are per module to cap call-graph
cascades. Constructive folds reserve their added setup operations against the same budgets as an
inlined call at the same place before being planned, so the bound covers folding as well as
inlining; a fold that does not grow the function is always accepted, so that a function at a
budget still folds what inlining exposed. The specialization population is measured before
optimization; the owned-variant source population is the declared bodies plus completed
specializations entering that final pass. Neither kind of generated output enlarges its own
allowance. For each generated-variant budget, the fixed number is a minimum total allowance and
the scaled number replaces it once larger; the two are not added together. Growth is measured
against the pre-optimization size, or each round would grant it afresh.

## The optimization report

`CompilerSession::optimization_report`, surfaced as `--optimization-report` in the REPL. It is
**almost entirely derived rather than instrumented**: on request the report re-classifies each
remaining call site with each pass's own predicate, so those answers cannot drift from what the
passes decide. A tiny artifact aggregate records rewrites such as removed bounds checks, because a
deleted operation cannot be reconstructed from final MIR.

It counts call sites before and after rather than "folds", which stopped being derivable once
inlining could duplicate calls.

Its blind spot is worth knowing: refusal reasons classify **call sites**. A dead `dict_entry`, a
redundant clone, a layout witness that substitution made unnecessary — none of these is a call site,
and every one of them was found by reading generated MIR instead. A pass needs an explicit aggregate
if its most useful result would otherwise disappear without a count.

## Invariants

- Under debug/test gating, `verify_function` checks raw lowering and generated optimizer inputs
  before another pass consumes them, then every final declared and specialized optimized body
  after whole-module cleanup. Verified snapshot restoration uses the same check under
  `std-snapshot`, including default release builds. Intermediate pass results never escape the
  optimizer. This is the primary safety net for every rewrite without repeating whole-function
  dataflow at every pass.
- **Block order is not a definition order.** A value may be defined in a higher-numbered block than
  its uses; the only requirement is dominance, which is a property of the CFG rather than of block
  numbering. `emit_mir` produces such bodies already — a `Case` whose scrutinee is itself
  source-fallible numbers its `invoke` successors above the alternative heads that read it. The
  verifier therefore resolves a `Pointee`/`Same` result role on demand from `value_definition`
  instead of assuming its walk has already reached the operand's definition.
- Optimization never changes a program's observable result or its source-failure behaviour. It may
  change fuel and call-depth consumption, which are sandbox policy rather than source semantics.
- **A rewrite must make progress.** A pass may not report having changed something when its rewrite
  reproduces its own input: the driver loops until nothing changes, so a self-reproducing rewrite
  spins to the round cap reporting progress the whole way.
- With optimization off, MIR is byte-identical to an unoptimized build.
- **Session-dependent values must not be frozen into MIR.** Variant tags remain symbolic in cached
  HIR/MIR and a backend resolves them through the session's `Ustr`/`u32` table. Folding an
  `extract_tag` result into an ordinary integer constant would bake one session's compact ID into
  portable IR; its opaque MIR role prevents that representation-confused rewrite.
