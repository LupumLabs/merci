# merciful

`merciful` finds disconnected proof components and integration gaps across a
[MerCI](https://github.com/LupumLabs/merci) project's Lean declaration graphs.

It is read-only: it loads the committed claim manifest and the Lean declaration
graphs recorded by `merci check`, partitions the checked declarations into
connected components (*forests*), and highlights pairs of separate forests that
the project manifest relates—even though no Lean theorem connects them yet.

## Install

```sh
cargo install --locked merciful
```

Or via Python packaging:

```sh
pip install merciful
# or run directly with uv
uvx merciful --help
```

## Usage

```sh
merciful forests marcellus    # connected proof components, their claims, and loose lemmas
merciful bridges marcellus    # disconnected proof components related by premises, uses, or names
merciful --json ...           # JSON output
```

From a local MerCI checkout, run `cargo run -p merciful --`.

## Commands

- **`forests <project>`** — Groups all checked Lean declarations into connected
  components (*forests*) along `uses` edges. For each forest, reports the claims
  proved in it, the Lean modules it spans, counts of written vs. Lean-derived
  declarations, and any *loose* top-level lemmas (written declarations unused by
  any theorem or claim) along with the nearby claims they reach.
- **`bridges <project>`** — Reports pairs of disconnected forests that are
  nonetheless related in the project, ranked by evidence:
  - `premise`: a claim in one forest lists a premise proved in the other.
  - `uses`: a software component in one forest depends on a component whose
    claims are proved in the other.
  - `name`: the two forests (and no third) define a declaration with the same
    trailing name.

  A bridge identifies where two proofs stop short of composing—for example,
  when component `A` calls component `B` and both have proofs, but their Lean
  models never connect.

Both commands refuse to guess if any Lean check's declaration graph is missing
or stale, printing the exact `merci check` command needed to refresh it.

For claim dependency cones, unused declarations, and `sorry` blocker analysis,
see [`merciless`](https://github.com/LupumLabs/merci/blob/main/merciless/README.md).

## License

Licensed under [GNU AGPL version 3 only](https://github.com/LupumLabs/merci/blob/main/LICENSE).
