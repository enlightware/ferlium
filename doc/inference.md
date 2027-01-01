# Inference

How the compiler relates types, mutability, and effects: the constraints produced by expressions,
how the solvers interpret them, and how effect solutions are published in type schemes.
See [generic-instantiation.md](generic-instantiation.md) for how callers instantiate those schemes.

## Foundation

Ferlium's theoretical foundation is HM(X), as developed by Odersky, Sulzmann, and Wehr in
[Type Inference with Constrained Types](https://infoscience.epfl.ch/bitstreams/599e87e9-0212-49ea-ae4d-6a497b5b5259/download).
HM(X) parameterizes Hindley–Milner inference by a constraint domain and its solver. Ferlium's
type, trait, mutability, and effect constraints belong to that language-specific domain.
The framework's principal-type guarantees depend on conditions on the domain and solver;
citing HM(X) does not establish those guarantees for every implementation choice below.

## Compilation environment

Trait selection and coherence use the current module, std, and the modules imported or referenced anywhere in the source, together with their dependencies.
This environment is fixed for the whole compilation, including the optional final expression.
Unrelated loaded modules cannot change inference.

## Effects and trait selection

Changing only effect annotations or inferred effect bounds cannot select a different impl. It can
change the effects of that impl's application, or make the application ill-typed. An effect is an
upper bound used for checking, so an approximation must not change what a program runs.

So selection has two steps. It first finds the impl by structure, with all effects ignored, in the
head and throughout prerequisites. Coherence uses the same view, so impls that differ only by
effects overlap. The effects are then checked on that impl, and a mismatch is an error: never a
reason to try another impl or to derive one.

A requirement of the code being inferred is not an impl: it supplies evidence only for equal
inputs, effects included, as that is what its caller provides. So an effect in a requirement can
change which outputs inference can establish, never which impl is selected.

To keep this true by construction, each effect in an impl's inputs must be a variable of the impl,
used once. An impl whose methods perform such an effect exposes it as an output effect of its trait.

Derived dictionaries are shared at erased effects, which is valid as derivable traits have no outputs
and an impl method cannot perform an effect its trait does not expose. Source impls that a derivation
needs for a member are still applied with the real effects, so that their prerequisites hold.

Impls of a trait without outputs may require one another in a circle: an application asked for
again while it is being selected holds if that selection does, provided that each application on
the circle allows it. A trait with outputs does not, as the circle would have to give them, nor
does a derivation built from its members before it exists, such as a derived default. This is for
applications whose types are known: a definition that [builds evidence itself](#public-requirements)
for generic types builds no such circle.

An application is derived only if no written impl's head matches it, effects aside: a written impl
that matches serves it alone, and its failing prerequisites are an error. With coherence, at most
one impl can then serve an application, so which one does, and whether it holds, does not depend
on the order of the requests (within the recursion limit). A written `Value` impl, which also
decides how values are copied and dropped, removes the derived `Value` for every instantiation of
its type.

## Output ownership

An impl applies to an application when the application is an instance of its head and its
prerequisites hold for every instantiation of it, through impls or through the requirements of the
code being inferred. A matching head is not enough: impls may share a head when their prerequisites
are disjoint. The impl that applies gives the application its outputs, whether the application is a
requirement of a body, a written requirement or one that it implies, and whoever supplies its
evidence. It decides only if no other impl applies, or could once a type still to be inferred is
known: what it decides then stays true. Whether another could is told from types alone and errs on
the side of yes, which leaves the output as the code states it.

So an output left to inference takes the impl's, and a written generic in its place is an error,
also in a body that never uses the requirement. Two exceptions: a generic that the inputs of an
impl's header determine takes what the impl that applies gives it; and a default method is checked
once for every impl of its trait, so no impl decides the outputs of its trait or of its parents
there.

Finding the impl determines variables of that impl only: the code keeps every choice that its
contract allows, of types and of effects. A prerequisite reads its inputs as the head and the other
prerequisites give them, never as its own outputs would. An input may still be a variable of the
impl: what provides the prerequisite is then what provides it whatever that variable is, and its
output may determine the variable. If `A: Mark` gives `Tr<A, B>` for every `B`, with `Out = B`, the
prerequisite `Tr<A, B |-> Out = int>` makes the impl's `B` an `int`. An impl with a variable that
nothing determines does not apply. An effect of the impl is the application's if the head names it,
else the least that its prerequisites give it (see [effects in a trial](#effects-in-a-trial)).

The answer does not depend on the order of prerequisites, of requirements or of items. A search
that cannot tell is an error only if its answer could still change what is inferred. The evidence
of the impl is then built and checked as any other: a failure there is an error, or a condition on
the callers where a written effect generic takes part, never a reason to choose again.

## Impls not known yet

As inputs select at most one impl, the input types of an impl must determine its output types,
directly or through the outputs of its requirements. Coherence compares impls by their inputs and
requirements only: different outputs never make two impls disjoint.

Adding impls keeps positive conclusions true: an impl applies, two impls overlap. It can make
negative ones false: no impl applies, this is the only candidate, derive since none is written,
these impls are disjoint. So the compiler draws no negative conclusion that an impl still to come
could change.

Within a module, impls and the functions they use may come in any order. An impl not inferred yet
is pending, unless its header and `where` clause leave nothing to inference: it is then known
before it is inferred. A generic that the inputs of the header do not name is left to inference,
as an impl that applies to a requirement of the clause may give it a type. An item whose inference
drew a conclusion that a pending impl could change, negative or about which impl
[applies](#output-ownership), is undone, and retried once another item is done, so each item is
inferred as against the complete module. Once no item can progress, an item stops waiting for the
impls that need it: they are inferred after it, and an output that they would decide stays generic.
If no wait can end that way, the compiler reports that the items depend on each other, and impls
that need each other's interface then write it. A requirement whose only unknowns are written
generics, and whose evidence is unused, is kept for the caller without selecting an impl, so a
generic impl and a helper it uses may call each other.

Across modules, another module may implement a trait for its own type, which may later replace a
type variable. Coherence therefore treats a requirement on a type variable as satisfiable. Once a
module's impls are all known, each is checked against every other impl of its trait.

## Publication policy

Type subtyping and effect inclusion follow the same design choice: retain directional constraints
while inferring a body, then publish a scheme in the existing language, without residual subtype
or effect-inclusion bounds. Existing trait constraints remain part of schemes. Preserving principal
types across publication boundaries is not a goal; readable signatures and a simpler scheme
representation take precedence over retaining every valid typing.

Publication may conservatively strengthen constraints through eligible polarity-based substitutions
and by merging related inference variables. Every original obligation must then hold for **every
instantiation allowed by the published scheme**, under its environment and declared constraints.
Finding one satisfying assignment is insufficient. Reject publication if its choices cannot be
validated; never silently discard a bound. Rigid parameters, captured variables, invariance, and
trait obligations restrict the choices. This strengthening belongs at publication, not in eager
constraint propagation, where it could reintroduce order dependence.

For types, `fn choose(c, f, g) { if c { f } else { g } }` can publish `(bool, a, a) -> a`
instead of retaining subtype bounds between three separate variables. Call-site subtyping can
still join `() -> Never` and `() -> int` at a fresh `a`. Some generality is lost, however:
invariant containers can prevent call-site widening from recovering distinctions merged at
publication. The policy accepts that limitation; validation preserves soundness, not completeness
or principal types. Order independence of publication still needs its own validation.

The type and [effect](#publication) solvers implement this contract with different reduction rules.
Type publication selects representable joins and meets, and may strengthen remaining relationships
to equal types, except for modes, callable effects and subscript members, which the join or meet
still decides; an unknown typed this way gets effects of its own. Every original bound must remain
satisfied after these choices. Explicit type parameters must remain distinct and polymorphic.
Ferlium has no top type or general union/intersection constructors, so joins such as `int` with
`bool` can fail.

Structural constraints made resolvable by a pass are retried before trait improvement. In particular,
a projection must reveal its connection to a written generic before an impl can narrow its result.
When an impl is matched against a use, a type of the impl that the fields it reads bound from below,
as its output can be, is the least type above them, as inference would choose.
The outputs of an impl are functions of its inputs, so the match finds them from the inputs and
compares them with the outputs that the use requests afterwards: a requested output that is still
partly unknown, as a function of an argument to be inferred, does not stand for them.
This also holds while a function is inferred, when the only impl that can apply does so whatever
its generics are: its output is then known in the function up to these generics, though the
requirement stays for the caller.
The representation of a type is told by its head alone, whatever its arguments are, in a match as
in a body: an impl that reads through a type, or an element of a tuple, applies to that type with a
generic inside.

The members of a subscript share one signature and one set of requirements.
Inference checks them together, even if neither calls the other.
Each member has its own effects.
The `ref` member takes an `&access` parameter by value and the `mut` member takes it by mutable reference.
A shared `ref mut` body must type-check for both uses.
A first-class subscript carries the evidence needed by either member.

A declared field projection has the requirements and effects of its subscript.
Its receiver is `&access`, as for a stored field.
Each access keeps its own instantiation, even if inference only discovers the receiver type later.
Within a [recursive group](#where-constraints-come-from), named, field and first-class uses share the group's type instance and receive evidence when the group is complete.

### Public requirements

Before publishing an exported function, subscript or implementation, requirements mentioning
private types or traits are reduced in the defining module. An impl can be selected only if it
applies uniformly, without choosing unresolved input types, and no other candidate could apply
after instantiation. When only one visible head can match, it matches uniformly, and the trait
has no derivers, reduction checks its prerequisites directly within the reduction work limit,
without first repeating a speculative search through them. Competing heads still require
applicability probes.
Independent variables remain generic, including those occurring only in a function's result and
outputs supplied by public prerequisites. A uniformly selected impl may determine its own outputs;
these substitutions also reach the impl head and bodies. A cycle of output dependencies alone does
not establish determination.
What a selected impl requires of the structure of a type whose head is known, its representation,
a field, an element or a variant, is answered there by the type, as a use in a body is, whether
the type is private or not, and leaves only what that access takes, such as the layout of a
generic member.

The compiler records these choices and elaboration replays them without selecting impls again.
The defining body constructs private dictionaries from the public evidence its caller supplies.
Ground public requirements are discharged in the provider; retained public requirements are solved
in the caller's scope, even if the provider has a private impl for the caller's type. Published
requirements therefore mention only public names, and callers need no access to private impls.

Missing evidence and reductions exceeding the work limit are errors at the definition. Recursive
`Value` construction may pass through custom impls when it refers back to a generated dictionary:
the custom dictionary is built inside a generated entry using its self evidence. This preserves the
custom methods without eagerly building cyclic captures. Cycles consisting only of source impl
prerequisites remain errors there, for any trait. Other derivations currently require ground inputs.

As with other inferred requirements, changing a private helper may tighten the published contract.
A [written clause](#written-requirements) fixes the contract instead.

### Written requirements

A written `where` clause of a function, subscript or implementation is complete.
Callers supply exactly the trait requirements it lists, and the definition solves every other trait requirement of its body itself, or is an error.
A trailing `..` makes the clause partial: what it does not list is inferred and published as without a clause.
`where nothing` is the empty complete clause.
The clauses of structs, enums and traits have no body to infer from, and are complete already.

The definition solves its other requirements by the reduction of [public requirements](#public-requirements), with the written requirements as leaves instead of the public names.
A requirement whose trait and input types match a written one is left to the callers, as is `Value` of a type variable, which need not be written.
Its outputs, and those of the written requirement, are those of the impl that [applies](#output-ownership) to it, if one does.
Any other is reduced through the impls visible where the item is defined, and one that reaches no leaf is an error at its use.
A written requirement without generics is checked at the definition and is not published.
So the same body under a partial clause and under a complete one listing what inference would publish runs the same impls.
The `SIZE` and `ALIGN` constants that the compiler generates for a written `Value` implementation belong to its body, so they require what they read as its methods do.
Requirements on the structure of a type, such as a field, an element or a variant, are not trait requirements: they stay inferred and are published with the types they describe.

A written requirement implies the parents and `where` constraints of its trait, transitively, as every impl of the trait satisfies them.
The body may use these implied requirements, which changes no caller.
A dictionary gives the dictionaries of the requirements that its trait implies when the trait's application determines them, so the body reads these there, even where their types are known, and they never become parameters.
An implied requirement that the trait's application does not determine, such as one whose effect each impl chooses, matters only where the body uses it.
There, the definition answers it with an implementation if it mentions nothing that the caller chooses, no type or effect of the contract, written or inferred, however nested: the implementation then decides only what is local to that use, such as that effect.
Otherwise it becomes a parameter, which the caller supplies.
An impl whose clause writes its own head gets none of its parents from it: they are what the impl must have of its own, so they must come from elsewhere.

In a recursive group, a function with a complete clause reduces its requirements at each round, as when it is published, and shows the other functions what it publishes: its written, implied and structural requirements, with what reducing the others implies, such as effects that become one or a field of a type that an impl reads.
So the contract that settles is the one that is published, and each reference inside the group is checked against it.
A requirement that another function would add to its contract is an error.
Such a function currently publishes all its implied requirements, used or not.

In a written requirement, `_` stands for an output to infer, as in `S: Seq<Item = _>`.
Implementation headers and type and trait definitions do not allow it.

#### Rationale

Annotations are progressive: what is unwritten is inferred, what is written holds, and `_` marks one thing left to infer.
Types follow this rule, as `x: [_]` fixes the array and infers its element, and requirements follow it too: no clause, a clause ending with `..`, a complete clause.
A reader takes a `where` clause for the list of what callers must supply, as a written signature is in Haskell, Rust, Swift or Scala.
Were the clause only a lower bound, the contract of an item would depend on its body, and on the private helpers the body calls.

A missing clause stays inferred, because generic code composes requirements that nobody would write, such as those of the iterator combinators.
A complete clause is therefore a choice of the author, and it is a directive, not only a check: it decides who selects an impl.
Whoever writes one accepts that:

- the impls visible at the definition win, even over a more specific one that a caller sees;
- whether the definition is accepted depends on the impls visible there, not on its body alone;
- a dictionary that the definition derives is built at each call, where the caller of a partial clause could pass a constant;
- a type that carries a requirement must have a name: a generic of the signature, one bound to an output of a written requirement, or one that ascribes a value of the body.

The last point is why there is no projection syntax for the outputs of a trait: binding an output to a generic already names it, and with traits of several inputs a projection would repeat the whole requirement.

Structural requirements are left out of the clause because they describe a type and not a choice of impl: the type itself answers them, by its declaration, wherever it becomes known.

The rest of a list is written `..`, as in a pattern `S { a, .. }`, while `_` stands for one thing, so `where T: Ord, ..` and `Seq<Item = _>` each use the mark that fits.
An empty list cannot be written and no clause means inferred, so the empty complete clause needs a word.
`nothing` is an identifier that the parser recognizes after `where`, not a reserved word: `where nothing: Trait` remains a requirement on a type named `nothing`.

## Type relations

The structural solver in `src/types/type_inference/unify.rs` uses three relations:

| Relation | Contract |
| --- | --- |
| `SubType` | The current value is usable where the expected type is required. |
| `SameTypeWithSubEffects` | Equal type structure and mutability, with directional callable effects. |
| `SameType` | Exact equality, including nested callable effects and mutability. |

Function subtyping is contravariant in arguments and covariant in results and effects. An argument
the actual callee may mutate requires a mutable contract and an invariant type. Read-only arguments
remain contravariant even when the expected contract permits mutation. Named type arguments use
exact equality: without variance analysis, a parameter might occur in an argument or mutable
position in its definition.

Each member of a subscript tells how it takes each argument. Subtyping of subscripts applies the
argument rules above to each member that the expected type has.

Subscript results are covariant only when the expected capability does not expose a mutable
member. A mutable result permits replacing the stored value, so its complete type, including nested
callable effects, must match exactly. A coercion may discard mutable access and widen the readable
result. This depends on the expected result capability, whereas argument write-back depends on the
actual callee's access.

An annotation on `let` or `let mut` gives the new binding's type.
The initializer may have a subtype.
An expression ascription `(x: T)` also accepts a subtype when reading `x`, even if `x` is mutable.
If the consumer can write through the ascription, the storage type must match `T` exactly.
Currently, only an ascription on a variable preserves write access.
For example, `(p: P).a[0] = 7` works, but `(p.a: [int])[0] = 7` reads `p.a` as a value and is refused.

In an annotation, each `_` is inferred on its
own, and so is each effect that a function type leaves unwritten; one that a type alias repeats
stays one unknown. Mutable call arguments require the reverse compatibility check whenever the
actual callee can write.

A bare variant constructor requires its type to contain the tag. Qualifying the tag with a
structural sum type alias gives the constructor the full expanded type, with fresh unknowns
for its parameters. A qualified pattern constrains the matched value to that same type.
An alias to a struct or enum uses the original declaration's constructors and constraints.
Each use infers fresh arguments for the alias while preserving the arguments it fixes.

Types are normalized before comparing structure: type variables through the unification table, and
effect variables to what the effect solver holds them equal to. Effects made equal are then written
alike, and a substituted type is a normalized one, so the two forms can be compared.
Recursive types are compared with an active set of ordered type pairs and their relation; a
comparison under subtyping cannot discharge one that requires equality. The active set tracks the
current recursion path rather than caching successes across later variable bindings.

## Bounds and selection

Unknown subtype endpoints remain directional bounds. Concrete lower and upper bounds propagate
through variables; variable cycles become equalities. Structural comparison decomposes concrete
pairs into further obligations.

Selection coordinates with trait and projection solving. It defers choices that still depend on
pending outputs, including dependencies through nested types and projected members. A symbolic
join or meet is usable only when its constructor decisions hold for every remaining instantiation;
otherwise the bounds stay unresolved until conservative publication. When a decision depends on the
unknowns, what the bound needs decides. A relation the bound cannot exist without, such as one type
for the storage that two uses write, is required: it is solved with the rest of inference, and the
other decisions assume it. The others have a fallback, such as dropping a writable member, taking
an argument by value, or a nested meet being `never`; they wait, and publication takes the
fallback, which keeps the operands independent.

Eligible numeric and unit defaults run before publication. Defaults made eligible by publication
are retried in both expressions and function bodies, and the resulting obligations are rechecked.
Defaulting respects the current signature, explicit parameters and their connected constraints;
delaying a subtype relation must not make a generic variable appear local.
A constraint connects the types that determine the others to them, but not conversely: a
record or tuple to its fields, and a trait's inputs to its outputs.

## Never

`Never` is bottom only in the subtype relation: `Never <: T` holds for every type, but a concrete
type other than `Never` cannot satisfy `T <: Never`. Both equality relations require `Never` to match `Never`.
This is structural identity, not an analysis equating all uninhabited types.

For an unresolved inference variable `a`, `Never <: a` imposes no restriction; another branch
can determine its type. Conversely, `a <: Never` and equality with `Never` bind `a` to `Never`.
Defaulting to `Never` happens in separate steps with their own eligibility checks: unconstrained
diverging returns, unused variant payloads, and finally type variables of a body or its closures
that no signature reaches and no obligation depends on, such as the parameter of a closure never
called. A `Value` obligation depends on a variable only through the evidence its dictionary needs,
so the element type of an empty array stays undetermined. Bottom is neither an inference wildcard
nor a universal default.
In particular, selection does not resolve incompatible upper bounds, such as `a <: int` and
`a <: [b]` from `a[a]`, to their meet `Never` or to a type containing it: that is a type error.

A call may be found to diverge only after its uses were typed, when the type of its callee is
known late. Its result, bounded by `Never` alone, then becomes `Never`. No value of `Never`
exists, so the `Value` of the unit type stands for its own.

With `diverge: () -> Never` and `one: () -> int`, either contributor order in
`if c { one } else { diverge }` infers a callable returning `int`. Callable joins may also infer
`Never` arguments when that is the representable common contract. Such a callable value can be
stored, but an ordinary inhabited argument cannot be passed to it. Eligible numeric defaulting
runs before the fallback for an otherwise unconstrained diverging expression.

Value returns, annotations, and match arms use directional compatibility. Structural projections,
trait identities, and invariant type positions retain structural equality. A place-returning or
yielding expression that diverges before producing a place needs no equality check for that place;
its effects are still retained.

A callable returning `Never` is itself an ordinary function value. Return covariance permits
`() -> Never` to satisfy `() -> int`, subject to effect inclusion, but not the reverse.
Containing `Never` does not bypass named-parameter invariance or mutable-argument checks, and a
fallible diverging callable cannot satisfy a pure callable requirement.

These rules follow the standard [bottom subtype rule](https://www.seas.upenn.edu/~cis5000/cis500-f02/lectures/1106-4up.pdf).
The distinction between bottom-to-any compatibility and equality with an inference variable is
also described in the [Rust compiler's coercion documentation](https://rustc-dev-guide.rust-lang.org/hir-typeck/coercions.html).

## Mutability and places

Mutability constraints distinguish having at least the required access from having exactly the
same mutability. A mutable place can satisfy a read-only requirement; a read-only place cannot
satisfy a mutable requirement. Both same-type relations require equal mutability. The solver
resolves the mutability constraints of expressions before structural type relations, so callable
comparisons know which arguments require invariance, [open modes](#argument-modes) aside. It
saves the first error from these constraints and reports it only if solving types succeeds or
reports a mutability error. Mutability is not abstracted over in type schemes.

An ordinary return accepts a subtype of the declared result.
For a subscript member, the [type relation](#type-relations) depends on what the caller can do with the result.
A read permits narrower callable effects (`SameTypeWithSubEffects`).
A write requires the exact type (`SameType`) because the caller can replace the value.
This applies both to a place returned directly and to a result supplied by `yield`.

### Argument modes

The callee determines whether an argument is passed by value or by mutable reference.
Passing a mutable variable to `f` does not by itself make `f` a writer.
Inference uses the body of a lambda, the types of functions assigned to a mutable local and any annotations to determine the modes.

A mode is open until inference knows how the callee takes that argument.
Checks that depend on it must wait, including write-back compatibility, callable joins and meets, and any trait or subscript member selection that depends on the mode.
Otherwise the check could decide the very mode it needs to know.

Before publishing a signature, inference defaults each mode that no pending constraint can determine.
It defaults mutually dependent modes together and solves the constraints they release before continuing.
The default is by value, except for a subscript receiver on a write, which defaults to mutable.
This gives an unconstrained receiver the behavior of `&access`.
Defaulting a read to mutable could select a different member and change the effects of the program.
It could also introduce an overlap in a call such as `g(q, q)`, where either argument can be mutable but the two cannot both be mutable.
An annotation can resolve a conflict between the defaults and the required modes.

### When snapshots and cleanup require `Value`

Binding a value does not by itself require a copy.
For example, `fn count(v) { len(v.data) }` and `fn count(v) { let d = v.data; len(d) }` have the same signature.

Once argument modes and field projections are known, inference decides which [operands](hir-ownership.md#access-chains-and-call-arguments) and [immutable bindings](hir-ownership.md#local-storage) need snapshots.
It considers writes on every path that can reach a later use, including across loop iterations.
An earlier snapshot can protect later aliases from those writes.
A read through a chain with an observable [slide](hir-ownership.md#subscripts-and-projection-evidence) also needs a snapshot so the chain can close before the next operand.
A `ref` member needs a snapshot if it yields a value borrowed from a parameter other than the receiver.
Inference includes the resulting `Value` requirements in the signature.

Cleanup can require `Value` independently of copying.
If a slide fails, the caller must drop the pending result of the access or the value carried by a `return` or `break`.
Inference therefore requires `Value` for these values whenever the slide might fail.
When this depends on the access mode or the field selected, the requirement waits for that decision.
A `ref` member cannot fail after yielding, so it adds no such requirement.
See [source failure cleanup](mir-error-propagation.md#cleanup-and-escalation).

### Mutable locals

Without an annotation, a mutable local keeps the shape of its initializer and has the least type
of that shape that fits the initializer and every write, in whatever order. What widens is each
function, each subscript and each part not known yet, outside of named types, whose arguments are
invariant. An annotated local has its annotation as type, and only what the annotation leaves
out, such as an effect, is inferred.

Whether a use of a subscript held in such a local is a place or runs to a yield is settled with
the type of the local, as for a field of a type not known yet.

## Effect inference

### Effect rows

An effect row is a set of primitive effects (`read`, `write`, `fallible`) and at most one effect
variable; `()` is the pure row. A row with two variables is not a type: a declaration naming two
effect variables in one row is rejected, and so is a function whose effects would combine two
declared effect variables (`fn both<! A, B>(f: () -> int ! A, g: () -> int ! B) { f(); g() }`); such
declarations share one effect parameter instead. This is Koka's row shape, but function values are
related by inclusion rather than unified.

A function type `(A) -> R ! E` performs at most `E`, so a function with fewer effects can be used
where one with more is expected: function types are covariant in their own row and contravariant
in their parameters' rows. Widening the row of a first-class callable is a typing step only; it
needs no runtime adapter (see [abi.md](abi.md)).

### Where constraints come from

- **Function values** (arguments, returns, bindings, annotations, fields): the value's row is
  included in the expected one, recursively through parameter and result types.
- **Joins** (branches of a match or `if`, array elements, loop exits, writes to a mutable local):
  a type variable receiving a top-level callable gives it a fresh effect variable that each
  contributor's row is included in. This widening does not descend into named type arguments:
  joining already-typed `Box<Pure>` and `Box<Fallible>` requires equal callback effects and is
  rejected when those effects differ (see [Design choices](#design-choices)).
- **Invariant positions** (type and effect arguments of named types, the outputs of equal
  trait applications in one scope, the types behind `&mut` parameters, which are also written
  back): equality. Where it is exact, it unifies the two rows so that equal types stay
  syntactically equal: two lone variables merge, and a lone variable becomes the other row. Other
  equalities, such as `(read, a) = (read, b)`, which does not imply `a = b`, are kept as two
  inclusions.
- **Trait outputs**: the implementation's output effect relates to the requested one by the
  polarity of its occurrences in the trait's methods. An effect the methods perform is positive:
  the implementation's row is included in the requested one, so a pure `next` serves where a
  fallible one is allowed. An effect the methods receive through callbacks is negative and
  included the other way. An effect in both positions, or in an invariant one, is equal.
  Equal applications of a trait in one scope denote one implementation, so they share the output
  effects still being inferred. Two applications can become equal only when effects are final,
  as when a callback is passed on and the effect that its receiver has for it is found to be its
  own: their output types are made equal then. Fixed output effects are bounds that this
  implementation must all fit. A requirement inferred from a call implies the same output type
  equalities and effect bounds as a written one. Performed bounds intersect, received ones
  unite, and the shared effect takes the result. A row written with a variable is the effect itself.
  Applications that share that variable take their bounds together. Where inference writes
  the contract, it also uses what the code requires of the effect, as when a use needs it pure.
  A complete clause fixes the effect.
  Once published, a row reads as itself: the variables that it is the row of are frozen to it, and
  its generics are variables of their own, so it follows what inference learns of them later.
  An effect takes its row once no other requirement of the function can still become one of
  these applications and change the result, each output effect on its own. Inference does not choose one that still
  waits when solving has nothing left to do: the source writes that effect, or the types that
  tell the two requirements apart.
  Applications that differ only by effects have the same implementation, as effects do not
  select one, so their output types have the same structure, each with effects of its own: they
  are equal once their effects are removed. This holds in turn for the applications that take
  such outputs as inputs. A recursive output is left unknown until its implementation or its
  uses give its type, as its effects can repeat with any period.
  The output types of a resolved application are those of its implementation, effects
  included: unlike output effects, they have no polarity.

Declared effect variables (function, implementation and trait default effect parameters) are rigid
atoms: the body is checked against them and can neither specialize nor widen them.

An effect left unwritten in an annotation of a function or inside its body, or in a requirement
of the `where` clause of a function or of an implementation, is inferred, and never stands for a
declared variable: it is an inference variable of that annotation or requirement alone. So
`fn h<T>(x: T) -> int where T: Run { 1 }` accepts any implementation, and the effect of `Run`
joins the effects of `h` only if its body performs it. The signature of a trait method is fixed,
also when the method has a default body: an effect left unwritten there is the empty one, as it
is in a type definition.

An output effect that the header of an implementation leaves unwritten is inferred from its
methods, as an output type is: it is the least effect that covers what they perform, including
through the requirements whose methods they call. An implementation is announced before its
methods are checked, so that the module can use it in any order, only if its header writes all
its outputs.

A recursive group of functions behaves, for effects, as its unrolling: each
function calling copies of the others, down to functions that call nothing. Types keep one
instance per group; effects are instantiated at each reference to a function of the group.

Types are inferred first, for the whole group, with effects not related: effects do not decide
types, so nothing is lost. Effects are then found by rounds over that one inference. A round
gives each reference an instance of the contract of its function and reads the next contract of
every function, starting from the contracts of functions that call nothing. A contract is the
effects of a signature, the effect that the function performs, and its requirements with their
effects; it holds no type that a round found, so a round cannot change a type for the next one.
As in a published signature, an effect that only positive positions of the signature name, and no
requirement, is none in a contract: a reference then gets the effects that its function publishes.
The group is settled when every function gets its contract again: each body then confirmed the
contracts that it assumed, its own included, which is the rule for typing recursive definitions,
so the result is sound however the contracts were found. What a round assumes is provisional:
a function that fails in a round keeps its contract, and its error counts only once the contracts
have settled. A group that does not settle within a bound on the rounds is rejected. Falling back to joint
inference at that point would let the compiler’s round limit determine the published signature.

A requirement is of the function whose body makes it, and of a function that names another, at
the effects of that reference. Sharing a type does not make two functions need the same effects:
the output effect of a requirement is of one function, as the rows of its signature are.
When two functions make equal requirements, each keeps what it stated: for the other, a row is
what inference knows of it. A contract holds the requirements that its written ones imply, so a
reference gets them as a caller would.

For equal trait applications whose inputs contain no effect variables, the group shares
known bounds from the start. Otherwise, a provisional effect could circulate indefinitely
through recursive calls.

As contracts are provisional, a requirement that followed from an earlier one could go round a
cycle of references after no function makes it any more. So each requirement of a contract has
the length of its chain of references back to the function that makes it, and a group is settled
only when these lengths settle too: a requirement that only goes round has none that does.

A subscript of a recursive group is settled as a function is, with one difference: its bodies are
one definition. They have one signature, the effects of its types included, and one set of
requirements, those of all the bodies, as a value of the subscript gives its evidence to
whichever body a use takes. Each body has the effect that it performs. A use of the subscript by
name or as a field is a reference to the body that it takes, and a use as a value is a reference
to each body.

An effect that only inputs of a requirement name is ambiguous and takes its least solution (see
[publication](#publication)), so requirements that differ only by such effects are one at each
round. This does not make every group settle: outputs that requirements determine from one
another can still grow at each round.

### Solving

Each inclusion is split per solvable variable into three kinds of constraints over atoms (primitive
effects and rigid variables): lower bounds, ceilings (several ceilings on a variable all apply), and
masked inclusions `a ⊆ (M, b)`, by which the contents of `a` outside `M` flow into `b`. All are Horn
clauses, so the system has a least solution, which the solver maintains incrementally. Lower bounds
flow forward along the inclusions, and ceilings flow back. Every growth and every ceiling is checked
at once, so the result does not depend on the order in which constraints arrive.

An inclusion into a row with several solvable variables is a disjunction: in `read ⊆ (a, b)`, either
variable could take `read`, and no solution is the least. The solver defers it and decides each effect
separately. If the ceilings leave only one variable that can take the effect, every solution gives it
the effect: this is a fact, used at any time. Otherwise all variables that can take it do: this is a
choice, made only when effects are published or fixed as unobservable. A constraint added later can
contradict a choice, which is then an error.

The solution is least over atoms, with rigid variables kept opaque: the solver never asks which
primitive effects a rigid variable stands for. This matches the rows, which cannot name part of a
rigid variable either. If `A` is rigid, `A ⊆ (fallible, b)` gives `b` all of `A`, the smallest row
containing the part of `A` other than `fallible`. Solving over the contents of rigid variables would
find solutions that no row expresses, leaving publication to choose among approximations. It would
also treat the current primitive effects as the only ones, whereas a rigid variable stands for any
effects, including ones added later: adding a primitive effect would then reject programs accepted
before.

While inference runs, a row reads as every atom that it surely holds and the variables that can add
to them: `x` reads as `(read, x)` if `read ⊆ x`, and as `read` if also `x ⊆ read`. Only facts are
baked into rewritten constraints. Two rows are equal if each is known to be within the other, however
they are written. Trait applications whose inputs are equal in this sense are one, with one set of
outputs.

### Effects in a trial

The search for an impl tries candidates in trials, which it rolls back (see
[output ownership](#output-ownership)). A trial solves only its own effect variables. All others,
rigid ones included, are given, with what is known of them. An effect is known if one row is its
least solution whatever the given ones are. Any other is left unknown rather than approximated, as an
approximation could match evidence for another effect. For example, if `A` is given, `A ⊆ (read, j)`
makes `j` the part of `A` other than `read`, which no row names: an impl for all effects applies, and
evidence for `read` does not match. The search cannot tell if the evidence depends on an unknown
effect, or if too many variables depend on one another, as it tries all cases.

### Publication

Following the shared [publication policy](#publication-policy), published schemes carry no effect
constraints. The solution is encoded by substitution, using three documented approximations:

- **Ceilings**: a variable bounded above, directly or through the variables it flows into, takes
  the largest row its ceilings allow (their intersection).
- **Lower bounds**: the other variables related by inclusions merge into one variable, a declared
  one if their least solution holds exactly one, and each takes its least solution plus that
  variable. `fn compose(f, g) { |x| g(f(x)) }` publishes one variable for `f`, `g` and the result;
  callers still pass callbacks with different effects.
- **Masked inclusions** are published as inclusions.

Variables occurring only in effects that the published type performs, never in effects it
receives, take their least solution, as do the variables of a body that its type cannot observe.
What is observable depends on what is published: a function's signature and the effects that its
requirements determine; an implementation method's head, as the method is quantified over it alone;
a top-level expression's type, as it is not generalized. Derived implementations take the effects of
the callables in their input types at their least solution, as no derived method calls them.
Every retained constraint is then checked against the published rows; this validation makes each
published signature sound.

A requirement determines its outputs when its inputs are determined, as the types of a caller then
give them; the effect variables of the signature are determined to begin with. A variable that is
not determined, that an input of a requirement names and that no requirement gives, is ambiguous:
no call says what it is. Written as a generic, it is an error where the function is defined;
inferred, it takes its least solution, after which the outputs of its requirement are determined in
turn. Requirements whose inputs are only given by the outputs of one another, in a circle, determine
none of these effects, which are all ambiguous. This default is a choice of the language, as the one
for numbers is: a caller whose implementation needs more for that effect is refused.

### Design choices

Rejected alternatives: residual effect constraints in published schemes (principal, but needs a
scheme language, a simplifier and a display), restricting only by polarity (a positive trait slot
can still be pinned invariantly elsewhere), and an ambiguity diagnostic for disjunctions (it would
reject ordinary joins). The accepted cost is that merged variables and replaced ceilings make some
signatures coarser, and sometimes give a may-fail convention where a finer type would not.
Type and effect arguments of named types are invariant; this includes effects nested inside a
type argument. For example, `Consumer<(() -> int)>` cannot become
`Consumer<(() -> int ! fallible)>` when `Consumer<T>` stores a function accepting `T`:
the stored function may require a pure callback. Invariance also rejects some safe conversions,
such as widening a callback already stored in `Box<T>`; a variance analysis of named types could
relax this.

Order independence of solving is tested, not proved, and has two known exceptions: equalities kept as
two inclusions, such as those between rows of several variables, and output effects that share a
variable without being equal, such as `X` and `(read, X)`, which take their bounds one after the
other. The first affects precision and whether a generic effect is reported as ambiguous, and the
second can make one order of requirements an error. Whether validation can reject a function without
declared effect variables is open: a counterexample is to be investigated, not answered by weakening
validation.
