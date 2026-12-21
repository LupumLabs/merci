//! MerCI: proof-oriented CI, project auditing, pinned checking, and evidence recording.
//!
//! - [`audit`] provides fail-closed Rust source-capability inventories,
//!   declaration correspondence checking, and language-independent ledger
//!   reconciliation.
//! - [`capture`] parses `proofs/capture.toml`, verifies pinned Charon, Aeneas,
//!   and nightly `rustc` toolchains, and runs isolated Lean extraction.
//! - [`hygiene`] audits Rust workspace manifests, `.cargo/config.toml`,
//!   lockfiles, source files, and doctests using `toml` and `syn`.
//! - [`lean`] loads Lean 4 Lake workspaces without running Lean and checks
//!   declarative direct-import boundary policies.
//! - [`lean_build`] compiles Lean module sets in import order, several
//!   modules at once, reporting the failure a serial compile would.
//! - [`ledger`] maintains append-only RFC 8785 / RFC 9162 verification receipt
//!   ledgers with offline inclusion and consistency proof verification.
//! - [`titania`] implements RFC 8785 canonical JSON and RFC 9162 history-tree
//!   commitments.
//! - [`verify`] runs declarative repository verification suites (`proofs/verify.toml`)
//!   combining Cargo checks, standalone `rustc --test`, hygiene, capture checks,
//!   hermetic Lean 4 Lake builds, and Lake-less Lean module-set compiles.
//!
//! The `merci` binary pins project revisions (`pin`), runs configured checkers
//! (`check`), checks Lean import policies (`lean`), runs declarative
//! `capture.toml` extractions (`capture`), audits workspace hygiene (`hygiene`),
//! and runs verification suites with versioned receipts or pinned Helen handoff
//! (`verify`). For read-only claim and evidence queries over MerCI records, see
//! `wills`.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

pub mod audit;
pub mod capture;
pub mod hygiene;
pub mod lean_build;
pub mod ledger;
pub mod verify;

pub use mercies::lean;
pub use titania;

/// Resolve a project's checkout beside the standalone MerCI root.
///
/// # Errors
///
/// Returns the manifest error if Wills cannot validate a plain directory name.
pub fn sibling_checkout(
    workspace: &wills::Workspace,
    id: &wills::ProjectId,
) -> Result<std::path::PathBuf, wills::LoadError> {
    // Wills 0.1.1 places the root one level inside a larger repository.
    let checkout = workspace.checkout(id)?;
    let name = checkout.file_name().expect("validated checkout directory");
    Ok(workspace
        .root()
        .parent()
        .unwrap_or(workspace.root())
        .join(name))
}

/// Hold this guard while reading a generation of pins, records and Lean files.
///
/// # Errors
/// Fails immediately if a writer is publishing evidence.
pub fn read_evidence(workspace: &wills::Workspace) -> Result<std::fs::File, String> {
    let dir = workspace.root();
    let handle = std::fs::File::open(dir).map_err(|error| format!("{}: {error}", dir.display()))?;
    match handle.try_lock_shared() {
        Ok(()) => Ok(handle),
        Err(std::fs::TryLockError::WouldBlock) => Err(format!(
            "another merci command holds workspace {}",
            dir.display()
        )),
        Err(std::fs::TryLockError::Error(error)) => Err(format!("{}: {error}", dir.display())),
    }
}
