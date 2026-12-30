# Security Policy

## Reporting a Vulnerability

If you discover a security vulnerability in any Lupum Lab crate, binary, or
service, please report it privately rather than opening a public GitHub issue.

- **Email:** [hello@lupum.io](mailto:hello@lupum.io)
- **Canonical security.txt:** <https://lupum.io/.well-known/security.txt>
- **Preferred language:** English

Please include as much of the following as practical:

- Affected repository, crate, version, or commit SHA
- Minimal reproduction steps, input bytes, or proof-of-concept test
- Expected impact and any suggested remediation

We aim to acknowledge reports promptly, coordinate a fix before public
disclosure, and credit reporters if requested.

## Scope & Safety Posture

- Core Rust crates enforce `#![forbid(unsafe_code)]`, bounded allocations, and
  explicit refusal contracts on malformed or untrusted inputs.
- Automated CI workflows run with least-privilege `contents: read` permissions
  and pinned toolchains.
