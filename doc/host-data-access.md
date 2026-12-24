# Exposing host data to scripts

This note is for hosts, such as a game engine, that let scripts read and write data that the host
owns, without copying it into Ferlium values. It says which designs fit Ferlium's semantics and
why. The binary contracts are in [abi.md](abi.md), the sandbox rules in
[runtime-sandboxing.md](runtime-sandboxing.md).

## What Ferlium guarantees

A binding such as `let p = a.pose` keeps the value it reads.
Ferlium can read the pose in place or copy it at the binding if a later write would change what `p` sees.
It rejects overlapping mutable arguments.
These checks extend to host data under two conditions.

- **Changes are visible.** A host operation that changes data reachable by the script must take that data through a `&mut` parameter.
- **Independent roots stay independent.** Writing through one root must never change data reachable through another.

For example, suppose `a` and `b` are separate handles to the same body.
In `let p = a.pose; update_pose(b); consume(p)`, Ferlium cannot see that updating `b` changes `a.pose`.
Expose the bodies through a single root, as in `world->[body](id).pose`, or give each body a unique handle.

## Recommended: stable storage and native member addressors

Keep host data in place for the whole of a script run: queue the changes that would move or free
it (spawning, despawning, reallocating) and apply them after the script returns, as game engines
usually do with command buffers. A pointer into host memory then stays valid for as long as the
script uses it.

Expose members through [native member addressors](abi.md#native-member-addressors): the host
returns a pointer to the member, rooted in the receiver, and the script reads and writes it in
place.
An addressor returns the pointer directly and has no `yield`.
Generic code can read through it without copying or requiring `Value`.

## When the host must know that data is in use

If the host needs to mark data as in use by the script, expose the access as a field projection
whose `ref` member holds an owned guard.
Register the guard as a native type with a `Value` implementation.
Acquiring or cloning a guard adds one holder, and dropping it removes one.
The last drop clears the mark.

```text
subscript Body.pose(self) -> Matrix {
    ref {
        let guard = engine_use_pose(self.id);  // marks the pose in use
        yield guard.matrix                     // a native member addressor into host memory
    }                                          // releases one holder
}
```

With `let p = body.pose`, Ferlium can read the matrix in place.
The guard stays alive through the last read from host storage.
If the script writes the pose before the last use of `p`, Ferlium copies the matrix at the binding.
The copy can outlive the guard.

On normal return or a source failure, the guard is released by the end of the enclosing block.
[Poisoning](runtime-sandboxing.md) skips further Ferlium cleanup, including `Value::drop`.
The host must be able to revoke outstanding marks when it discards the run.

Keep the mark invisible to the script.
The [optimizer](mir-optimization.md) may remove an unused clone together with its drop.
Use the mark to defer changes on the host side.
A script can write the pose after its last read even if the guard is still alive.
A run-time borrow check such as a Rust `RefCell` borrow held by the guard could reject that write.

Run `cargo run --example host_data` to try the [label example](../examples/host_data/main.rs).
Its [projection](../examples/host_data/label.fer) lends a host string and notifies the host after edits.
The example trusts a fixed script to use one label.
For arbitrary scripts, keep guard acquisition private and prevent scripts from creating or copying
handles that give independent write access to the same data.

## Writing host data in place

For an assignment or compound assignment, a `mut` member resumes after the write.
For a `&mut` argument, it resumes when the call ends.
A chain of projections or several disjoint `&mut` arguments can keep multiple accesses open.
They close in reverse order once the whole chain or call is done.
A `let mut` binding owns a copy and keeps no mutable access open.

Writing an element through a mutable addressor or a `mut` member can update the matrix in place.
The guard and the suspended member may still need storage of their own.

```text
subscript Body.pose(self) -> Matrix {
    ref {
        let guard = engine_use_pose(self.id);
        yield guard.matrix
    }
    mut {
        let mut guard = engine_use_pose_mut(self.id);
        yield guard.matrix;                    // the caller writes in place
        engine_pose_changed(self.id)           // runs right after the write
    }
}

body.pose[0] = 1.0
```

Only the `mut` body can notify the host after the write.
A shared `ref mut` body also serves reads and must end quietly.
The script can reach individual elements through the matrix's addressors or its [structural layout](abi.md#rust-structural-interoperability).

## When something must happen right after a read

If you need to log a read or release a resource before the next statement, make an explicit call after the read.
A guard can stay alive until block exit, and a member that serves reads cannot run code after `yield`.

## What to avoid

- Host operations that move or free data that a script may hold a pointer to, without taking that
  data as a `&mut` parameter.
- Two values held by a script that reach the same mutable host storage, such as cloned entity
  handles.
- Host state, such as marks, that only guest destructors clean up.
- Run-time borrow flags that duplicate what Ferlium already checks statically.
- Effects after the `yield` of a member that serves reads.
