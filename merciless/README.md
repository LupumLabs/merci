# merciless

`merciless` audits Lean proof dependencies for a
[MerCI](https://github.com/LupumLabs/merci) project: what each claim depends
on, which declarations no claim uses, and which `sorry` sites block which
claims.

It is read-only: it joins the committed claim manifest with the Lean
declaration graphs recorded by `merci check` (while holding a shared evidence
lock via `merci::read_evidence`) without modifying the workspace.

## Install

```sh
cargo install --locked merciless
```

Or via Python packaging:

```sh
pip install merciless
# or run directly with uv
uvx merciless --help
```

## Usage

```sh
merciless cone marcellus BUDGET-TRANSACTIONAL   # checks, modules, and declarations a claim depends on
merciless unreached marcellus                   # written declarations not used by any claim
merciless sorry marcellus                       # open proofs (sorryAx), ranked by blocked claims
merciless --json ...                            # JSON output
```

From a local MerCI checkout, run `cargo run -p merciless --`.

## Commands

- **`cone <project> <claim>`** — Walks a claim's supports, linked model claims,
  and premises down to every check, Lean module, and declaration its theorems
  reach. Reports if any required declaration graph is missing or stale.
- **`unreached <project>`** — Lists, per module, written declarations that are
  not in any claim's recorded proof dependencies and counts Lean-derived
  auxiliary declarations. Because proof terms can omit lemmas used by tactics
  (e.g. `simp only [lemma]`), declarations referenced in source outside their
  definition are listed separately as *named in source*—always recompile
  without a lemma before removing it. Withholds output if any Lean graph is
  missing or stale.
- **`sorry <project>`** — Lists every recorded declaration that depends on
  `sorryAx`, ranked by the claims whose cones depend on it (and flags open
  proofs that no claim depends on). Marks counts uncertain when any graph is
  missing or stale.

For connected proof components and missing integration bridges between proofs,
see [`merciful`](https://github.com/LupumLabs/merci/blob/main/merciful/README.md).

## License

Licensed under [GNU AGPL version 3 only](https://github.com/LupumLabs/merci/blob/main/LICENSE).
