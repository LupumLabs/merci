//! Lean claim dependency-cone, unused-declaration, and `sorry`-blocker auditor
//! for MerCI projects.
//!
//! `merciless` joins committed Lean declaration graphs (recorded by
//! `merci check`) with the claim graph to compute claim dependency cones,
//! declarations not reached by any claim, and `sorryAx` blockers ranked by
//! affected claims.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

pub use wills::less::{Blocker, Cone, Less, Unreached, Withheld};
