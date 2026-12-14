# merci-ui

`merci-ui` renders `merci.dev`: the claims, checks, and proof graphs of every
public Merci project, as searchable static pages and `status.json` documents.
It reads what `wills` evaluates and changes nothing.

```sh
merci-ui site --out <dir>                       # every public project
merci-ui site --out <dir> --compare marcellus=<rev>
```

Run it with `cargo run -p merci-ui --`. `--compare` reads the pin at `<rev>`
from the project's Git objects, never its working tree.

`tests/committed.rs` renders the committed Merci tree and checks the chain,
the open `sorry`, the stale set, and the `status.json` digest. `tests/script.rs`
runs the pure parts of `merci.js` under Node when Node is on `PATH`.
