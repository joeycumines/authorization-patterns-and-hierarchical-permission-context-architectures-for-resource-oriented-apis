# buf-plugin-authz

A [Buf check plugin](https://buf.build/docs/cli/buf-plugins/overview/) for the
authorization declarations of RPCs. It runs the same interpreter as the server,
so `buf lint` finds the declarations that the server would refuse.

## Set up

Build the program and put it on `PATH`, or name its full path in `buf.yaml`:

```sh
cargo install --locked --path buf-plugin-authz
```

```yaml
version: v2
lint:
  use: [STANDARD, AUTHZ]
breaking:
  use: [FILE, AUTHZ]
  except: [RPC_SAME_IDEMPOTENCY_LEVEL]
plugins:
  - plugin: buf-plugin-authz
    options:
      option_package: authz.v1
```

`option_package` is the protobuf package that declares the options `method`,
`service` and `field`. Leave it out if that is `authz.v1`. The plugin reads
their numbers from the descriptors, so your copy can have any. A module that
does not see the package has no declarations to check. If you misspell the
name, that is every module, so try the plugin once on an invalid declaration.

Buf checks one module at a time. The plugin reads everything that the module
imports, but checks only the APIs that have a service in the module.

## Rules

Every rule is in the category `AUTHZ`.

| Rule | For | Reports |
| --- | --- | --- |
| `AUTHZ_VALID` | `lint` | a declaration that the server would refuse, and one that has no effect because no service option goes with it |
| `AUTHZ_STAYS_VALID` | `breaking` | the first of these again, because an API that cannot be interpreted cannot be compared |
| `AUTHZ_RPC_NO_DELETE` | `breaking` | an RPC that had a declaration and was deleted, lost it, or became `unimplemented` |
| `AUTHZ_RPC_SAME_EFFECT` | `breaking` | an RPC whose effect changed, for example from `READ_ONLY` to `MUTATING` |
| `AUTHZ_RPC_SAME_IDEMPOTENCY_LEVEL` | `breaking` | an RPC whose `idempotency_level` changed, except as below |

Fix the reports of `AUTHZ_VALID` and run Buf again. The plugin lists every fault
of the first step that fails, and later steps can find more.

A host can ask a person for consent depending on the effect of an RPC. That is
why a change of effect is breaking, even from `MUTATING` to `READ_ONLY`. Adding
an RPC, or the first declaration of an RPC, is not.

Buf's own `RPC_SAME_IDEMPOTENCY_LEVEL` refuses every change of
`idempotency_level`. The rule here takes its place, so you can turn that one off
as shown above. It allows an RPC to promise more, if the RPC has a declaration
in both versions:

- from `IDEMPOTENCY_UNKNOWN` to `IDEMPOTENT`, if the effect stays the same
- to `NO_SIDE_EFFECTS`, if the effect was and is `READ_ONLY`

For an RPC without a declaration it refuses every change, as Buf does. An
omitted level is `IDEMPOTENCY_UNKNOWN`.

If the earlier version of an API cannot be interpreted, its effects are not
known. Then its RPCs are compared only by their `idempotency_level`, and no
change of that is allowed.

## Review a release

A release can give a role more than it had without breaking anything. A new RPC
can even need only a permission that the role already has. `review` prints what
each RPC needs, what the server has to do for it, what changed, and what each
role gains or loses:

```sh
buf build -o new.binpb
buf build '.git#branch=main' -o old.binpb
buf-plugin-authz review --against old.binpb --roles roles.json new.binpb
```

```
Changes
  + gears.v1.GearService/TurnGear

Role mechanic
  UPDATE on gears.example/Gear
    + gears.v1.GearService/TurnGear
```

`roles.json` has the selectors of each role:

```json
{
  "mechanic": [
    {"resource_type": "gears.example/Gear", "class": "UPDATE"},
    {"resource_type": "gears.example/Gear", "operation": "get"}
  ]
}
```

An API that has services of several earlier ones is compared with each of them.
An API whose services are all gone is listed as removed, with what each role had
there.

The output always has the same order, so you can keep it in a file and compare
it in code review. The command fails if a declaration or a selector is not
valid. Without `--against` it shows a first release.
