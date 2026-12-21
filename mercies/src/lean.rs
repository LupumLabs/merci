//! Lean 4 Lake workspaces and their import graphs, read without Lean.
//!
//! The pipeline is pure past its one reader:
//!
//! 1. [`workspace::Workspace::load`] reads, through [`workspace::Files`]
//!    implementations and nothing else, `lakefile.toml`,
//!    `lake-manifest.json`, each pinned package's configuration, or the
//!    stand-in declared for its `lakefile.lean`, and the header of
//!    every `.lean` file its walk visits under the workspace and of every
//!    package module an import reaches. Each import is placed under the
//!    source roots of the workspace's libraries, the packages' and the
//!    toolchain's: the one root that claims it and holds its file provides
//!    it. Where several could, or none does, it is reported, never guessed.
//! 2. [`graph::Graph::of`] turns that into a direct-import graph.
//!
//! Lean trees outside Lake, compiled with `lean -R`, are read by [`roots`]:
//! the import closure of some modules below source roots, as one canonical
//! topological order a compile can follow. Static proof-trust scanning for
//! `sorry`, `axiom`, `unsafe`, compiler overrides, and kernel bypasses lives
//! in [`trust`] and is enforced alongside import boundaries by [`policy`].
//!
//! Headers are read by [`header`], the one Lean header grammar here: a port
//! of both of Lean 4.31's header readers that returns imports only where
//! both read them alike, and refuses otherwise. Not by `lean --src-deps`,
//! which exits 0 on headers it cannot read. Aeneas output is recognized by
//! its emission marker ([`aeneas`]), so generated modules form a class
//! without a list of paths. Untrusted text reaches diagnostics only through
//! [`quote`].
//!
//! None of this shares code with the site renderer.

#![deny(
    clippy::all,
    clippy::pedantic,
    clippy::nursery,
    clippy::dbg_macro,
    unused_results
)]

pub mod aeneas;
mod fields;
pub mod graph;
pub mod header;
pub mod host;
pub mod lake;
pub mod name;
pub mod policy;
pub mod quote;
pub mod roots;
pub mod trust;
pub mod workspace;

#[cfg(test)]
mod tests;
