# Contributing to MerCI

Thank you for your interest in contributing to MerCI.

## Licensing & Contributor License Agreement (CLA)

MerCI (`merci`, `mercies`, `merciful`, `merciless`, and `merci-ui`) is licensed
under the **GNU Affero General Public License v3.0 only (`AGPL-3.0-only`)**.

Because MerCI may also be offered under commercial dual-licensing terms,
external contributions require a Contributor License Agreement (CLA) before
merging. By submitting a pull request, you confirm that you have the right to
contribute the work and are willing to grant Lupum a perpetual, worldwide,
non-exclusive, royalty-free license to distribute and sublicense your
contribution under `AGPL-3.0-only` and commercial terms. Contact
**licensing@lupum.io** if you have questions before opening a large PR.

## Before Opening a Pull Request

Please run the standard workspace checks from the repository root:

```sh
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --locked --workspace --no-deps
cargo run --locked --bin merci -- verify run hygiene
cargo test --locked --workspace
```
