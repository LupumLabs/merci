//! Declarative Charon and Aeneas extraction over pinned toolchains.
//!
//! A repository declares its pinned toolchain digests and extraction targets in
//! `proofs/capture.toml`. This module separates:
//! - [`manifest`]: bounded parsing and validation of `capture.toml` into typed
//!   invariants;
//! - [`toolchain`]: environment sanitization, SHA-256 verification, and private
//!   staging into a proof-carrying [`toolchain::VerifiedToolchain`];
//! - [`extract`]: isolated Charon + Aeneas execution, clean-diff checking, and
//!   locked publication with rollback on replacement failure.

mod compare;
mod publish;
pub use publish::publish_lean_set;
pub mod extract;
pub mod manifest;
mod postprocess;
pub mod toolchain;

use std::path::PathBuf;

/// Errors returned while loading manifests, verifying toolchains, or running
/// Charon and Aeneas captures.
#[derive(Debug, thiserror::Error)]
pub enum CaptureError {
    /// Reading or writing a file failed.
    #[error("{context}: {source}")]
    Io {
        /// Context describing the failing operation.
        context: String,
        /// Underlying OS error.
        #[source]
        source: std::io::Error,
    },
    /// A manifest or input file exceeded its byte cap.
    #[error("{path} exceeds maximum size of {limit} bytes")]
    FileTooLarge {
        /// Path that exceeded the size ceiling.
        path: PathBuf,
        /// Maximum admitted byte length.
        limit: u64,
    },
    /// Manifest TOML syntax or schema validation failed.
    #[error("invalid capture manifest: {0}")]
    InvalidManifest(String),
    /// A requested capture target does not exist in the manifest.
    #[error("unknown capture target `{0}`")]
    UnknownCapture(String),
    /// The process environment carried a forbidden loader or compiler override.
    #[error("forbidden environment variable `{0}` is set")]
    ForbiddenEnv(&'static str),
    /// A symlink was encountered where only plain files or directories are allowed.
    #[error("symlink is not allowed at {}", .0.display())]
    SymlinkNotAllowed(PathBuf),
    /// A binary, dylib, or sysroot digest did not match the manifest pin.
    #[error("pin mismatch at {}: expected {expected}, got {actual}", path.display())]
    PinMismatch {
        /// Path whose digest disagreed with the pin.
        path: PathBuf,
        /// Expected 64-character lowercase SHA-256 hex digest.
        expected: String,
        /// Computed 64-character lowercase SHA-256 hex digest.
        actual: String,
    },
    /// A tool's reported version string did not match the manifest pin.
    #[error("{tool} version mismatch: expected `{expected}`, got `{actual}`")]
    VersionMismatch {
        /// Tool name.
        tool: &'static str,
        /// Expected version string.
        expected: String,
        /// Observed version string.
        actual: String,
    },
    /// An external tool invocation failed or timed out.
    #[error("{tool} failed: {detail}")]
    CommandFailed {
        /// Tool name.
        tool: &'static str,
        /// Diagnostic summary.
        detail: String,
    },
    /// Extraction succeeded but generated outputs drifted or violated invariants.
    #[error("capture `{capture}` check failed: {detail}")]
    CheckFailed {
        /// Capture target name.
        capture: String,
        /// Reason the check failed.
        detail: String,
    },
}

impl CaptureError {
    pub(crate) fn io(context: impl Into<String>, source: std::io::Error) -> Self {
        Self::Io {
            context: context.into(),
            source,
        }
    }
}
