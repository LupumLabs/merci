# mercies

`mercies` loads Lean 4 Lake workspaces and Lake-less source roots without
running Lean, checking declarative direct-import boundary policies
(`boundary-policy.toml`) and static Lean 4.31 proof-trust rules.

It parses `lakefile.toml`, `lake-manifest.json`, pinned package headers, and
workspace `.lean` imports directly in pure Rust, refusing symlinks, ambiguous
roots, and ambient Lean/Lake override environment variables.

For Lean trees compiled outside Lake with `lean -R`, `mercies::lean::roots`
reads the import closure of a module set below source roots as one canonical
topological order, refusing cycles, shadowed or case-folded names, members
under a toolchain namespace, and imports under a compiled namespace that no
root provides.

`mercies::lean::trust` performs a single-pass static proof-trust audit over
Lean 4.31 sources, flagging `sorry`, custom `axiom` declarations, `unsafe` /
`implemented_by` escapes, and unsound metaprogramming primitives under boundary
policies.

## Install

```sh
cargo install --locked mercies
```

## Usage

```sh
mercies lean --workspace proofs --policy proofs/boundary-policy.toml
mercies lean --workspace proofs --json
mercies lean --source-root lean --source-root tests/formal --exclude Aeneas --exclude Completion.Kernel --policy proofs/formal-boundary.toml --json
```

Run it from a local MerCI checkout with `cargo run --locked -p mercies -- lean ...`,
or through `merci lean` / `merci verify`.

## License

Licensed under [GNU AGPL version 3 only](https://github.com/LupumLabs/merci/blob/main/LICENSE).
