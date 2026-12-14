# mercies

`mercies` loads Lean 4 Lake workspaces without running Lean and checks
declarative direct-import boundary policies (`boundary-policy.toml`).

It parses `lakefile.toml`, `lake-manifest.json`, pinned package headers, and
workspace `.lean` imports directly in pure Rust—refusing symlinks, ambiguous
roots, and ambient Lean/Lake override environment variables.

## Install

```sh
cargo install --locked mercies
```

## Usage

```sh
mercies lean --workspace proofs --policy proofs/boundary-policy.toml
mercies lean --workspace proofs --json
```

Run it from a local MerCI checkout with `cargo run -p mercies -- lean ...`, or
through `merci lean` / `merci verify`.

## License

Licensed under [GNU AGPL version 3 only](https://github.com/LupumLabs/merci/blob/main/LICENSE).
