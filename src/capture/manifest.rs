//! Declarative `proofs/capture.toml` manifest schema and validation.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs::{self, File};
use std::io::Read;
use std::path::{Component, Path};

use serde::{Deserialize, Serialize};

use super::CaptureError;

/// Maximum admitted size of a `capture.toml` manifest (1 MiB).
pub const MAX_MANIFEST_BYTES: u64 = 1024 * 1024;

/// A validated 64-character lowercase hexadecimal SHA-256 digest.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct Sha256Hex(String);

impl Sha256Hex {
    /// Parses and validates a 64-character lowercase hexadecimal SHA-256 digest.
    ///
    /// # Errors
    /// Returns [`CaptureError::InvalidManifest`] if the string is not 64 lowercase hex digits.
    pub fn parse(field: &str, value: &str) -> Result<Self, CaptureError> {
        if value.len() != 64
            || !value
                .bytes()
                .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
        {
            return Err(CaptureError::InvalidManifest(format!(
                "{field} must be a 64-character lowercase hex SHA-256 digest"
            )));
        }
        Ok(Self(value.to_owned()))
    }

    /// Returns the digest string slice.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for Sha256Hex {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// How Charon is invoked on a capture target's Rust source.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum CaptureMode {
    /// Run `charon rustc` directly against a crate root (`src/lib.rs`).
    #[default]
    Direct,
    /// Stage a standalone leaf module behind a synthetic crate wrapper.
    Leaf,
}

/// Pinned Charon, Aeneas, and nightly `rustc` toolchain metadata.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ToolchainPins {
    /// Expected `charon version` output.
    pub charon_version: String,
    /// Expected `charon toolchain-version` and rustup toolchain name.
    pub rust_toolchain: String,
    /// Expected `aeneas -version` output.
    pub aeneas_version: String,
    /// SHA-256 digest of the `charon` binary.
    pub charon_sha256: Sha256Hex,
    /// SHA-256 digest of the `charon-driver` binary.
    pub charon_driver_sha256: Sha256Hex,
    /// SHA-256 digest of the `aeneas` binary.
    pub aeneas_sha256: Sha256Hex,
    /// SHA-256 digest of the zstd library linked by `aeneas`.
    pub aeneas_zstd_sha256: Sha256Hex,
    /// SHA-256 digest of the GMP library linked by `aeneas`.
    pub aeneas_gmp_sha256: Sha256Hex,
    /// SHA-256 digest of the pinned `rustc` binary.
    pub rustc_sha256: Sha256Hex,
    /// Filename of the rustc driver library inside the toolchain `lib/` directory.
    pub rustc_driver_file: String,
    /// SHA-256 digest of `librustc_driver`.
    pub rustc_driver_sha256: Sha256Hex,
    /// LLVM runtime libraries keyed by the exact loader filename.
    pub rust_llvm_sha256: BTreeMap<String, Sha256Hex>,
    /// SHA-256 digest over sorted sysroot `.rlib`/`.rmeta` files.
    pub rust_sysroot_rlibs_sha256: Sha256Hex,
    /// Optional SHA-256 digest over sorted `rust-src` files.
    pub rust_src_sha256: Option<Sha256Hex>,
}

impl ToolchainPins {
    /// Returns the `[toolchain]` field names that differ between `self` and
    /// `other`, in deterministic manifest order (empty when identical).
    #[must_use]
    pub fn diff(&self, other: &Self) -> Vec<&'static str> {
        if self == other {
            return Vec::new();
        }
        let checks: [(&'static str, bool); 14] = [
            (
                "charon_version",
                self.charon_version == other.charon_version,
            ),
            (
                "rust_toolchain",
                self.rust_toolchain == other.rust_toolchain,
            ),
            (
                "aeneas_version",
                self.aeneas_version == other.aeneas_version,
            ),
            ("charon_sha256", self.charon_sha256 == other.charon_sha256),
            (
                "charon_driver_sha256",
                self.charon_driver_sha256 == other.charon_driver_sha256,
            ),
            ("aeneas_sha256", self.aeneas_sha256 == other.aeneas_sha256),
            (
                "aeneas_zstd_sha256",
                self.aeneas_zstd_sha256 == other.aeneas_zstd_sha256,
            ),
            (
                "aeneas_gmp_sha256",
                self.aeneas_gmp_sha256 == other.aeneas_gmp_sha256,
            ),
            ("rustc_sha256", self.rustc_sha256 == other.rustc_sha256),
            (
                "rustc_driver_file",
                self.rustc_driver_file == other.rustc_driver_file,
            ),
            (
                "rustc_driver_sha256",
                self.rustc_driver_sha256 == other.rustc_driver_sha256,
            ),
            (
                "rust_llvm_sha256",
                self.rust_llvm_sha256 == other.rust_llvm_sha256,
            ),
            (
                "rust_sysroot_rlibs_sha256",
                self.rust_sysroot_rlibs_sha256 == other.rust_sysroot_rlibs_sha256,
            ),
            (
                "rust_src_sha256",
                self.rust_src_sha256 == other.rust_src_sha256,
            ),
        ];
        checks
            .into_iter()
            .filter_map(|(field, equal)| (!equal).then_some(field))
            .collect()
    }
}

/// Shared Lean provider whose already-verified declarations are deduplicated
/// out of a single-file capture after verifying layout-preserving equality.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SharedProviderSpec {
    /// Repo-relative path to the checked-in provider Lean file.
    pub lean_file: String,
    /// Lean import path replacing `import Aeneas` (for example `Max.EllipsoidCurlSource`).
    pub import: String,
    /// Lean namespace opened inside the generated capture namespace.
    pub namespace: String,
    /// Non-empty list of declaration name prefixes deduplicated against the provider.
    pub prefixes: Vec<String>,
    /// Optional explicit declaration emission order for retained local declarations.
    pub order: Vec<String>,
}

/// One validated extraction target in `[capture.<name>]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CaptureSpec {
    /// Target identifier (table key under `[capture]`).
    pub name: String,
    /// Extraction mode (`direct` or `leaf`).
    pub mode: CaptureMode,
    /// Repo-relative path to the Rust source entry file.
    pub source: String,
    /// Additional repo-relative Rust source files staged alongside `source` in `leaf` mode.
    pub extra_sources: Vec<String>,
    /// Crate name passed to `charon rustc --crate-name`.
    pub crate_name: String,
    /// Rust edition (`"2021"` or `"2024"`).
    pub edition: String,
    /// Single module path for `mode = "leaf"` staging (`mod` or `outer::inner`).
    pub leaf_module: Option<String>,
    /// Multi-module declarations emitted into a synthetic `#![no_std]` `src/lib.rs`
    /// when staging multiple files in `mode = "leaf"`.
    pub leaf_modules: Vec<String>,
    /// Cargo `--cfg feature="..."` flags passed to `charon rustc`.
    pub cfg_features: Vec<String>,
    /// Rustc lint names allowed via `-A <lint>` during extraction.
    pub allow_lints: Vec<String>,
    /// Non-empty list of `--start-from` item paths.
    pub start_from: Vec<String>,
    /// Optional `--opaque` item paths passed to `charon rustc`.
    pub opaque: Vec<String>,
    /// Optional `--include` item paths passed to `charon rustc`.
    pub include: Vec<String>,
    /// Lean namespace passed to `aeneas -namespace`.
    pub namespace: String,
    /// Subdirectory under `proofs/` holding committed Lean output.
    pub subdir: String,
    /// Single-file output name when `split_files` is false.
    pub lean_file: Option<String>,
    /// Whether Aeneas emits split `{Types,Funs}.lean` files (`-split-files`).
    pub split_files: bool,
    /// Whether Aeneas receives `-all-computable`.
    pub all_computable: bool,
    /// When true, verify extraction and zero external stubs without comparing/writing
    /// committed Lean files (unless `compare_to` is set).
    pub check_only: bool,
    /// Optional sibling capture name whose committed `{Types,Funs}.lean` must match.
    pub compare_to: Option<String>,
    /// When true, strip trailing blank lines from generated single-file Lean output.
    pub strip_trailing_blanks: bool,
    /// When true, pass `--remove-unused-clauses` to `charon rustc`.
    pub remove_unused_clauses: bool,
    /// When true, pass `--no-dedup-serialized-ast` to `charon rustc`.
    pub no_dedup_serialized_ast: bool,
    /// When set, omit exactly this many `@[discriminant isize]` lines from
    /// generated Lean output and fail closed if any other `discriminant` line remains.
    pub omit_discriminants: Option<usize>,
    /// When set, expand `@[discriminant isize]` on the named fieldless enum into
    /// explicit namespace-scoped `read_discriminant` and `instDiscriminant` definitions.
    pub expand_discriminant: Option<String>,
    /// Optional checked-in provider Lean file against which matching prefix
    /// declarations are verified and deduplicated.
    pub shared_provider: Option<SharedProviderSpec>,
    /// When true, extract under both `debug-assertions=no` and `debug-assertions=yes`
    /// (with `overflow-checks=yes` and `panic=unwind`) and require byte-identical Lean.
    pub verify_profiles: bool,
}

/// Parsed and validated `proofs/capture.toml`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CaptureManifest {
    /// Pinned toolchain configuration.
    pub toolchain: ToolchainPins,
    /// Named capture targets in deterministic sorted order.
    pub captures: BTreeMap<String, CaptureSpec>,
}

impl CaptureManifest {
    /// Reads and validates a `capture.toml` file from disk, enforcing `MAX_MANIFEST_BYTES`
    /// and refusing symlinks.
    ///
    /// # Errors
    /// Returns [`CaptureError`] on I/O, symlink, size, syntax, or invariant failure.
    pub fn load(path: &Path) -> Result<Self, CaptureError> {
        Self::parse(&Self::read_source(path)?)
    }

    pub(crate) fn read_source(path: &Path) -> Result<String, CaptureError> {
        let meta = fs::symlink_metadata(path)
            .map_err(|e| CaptureError::io(format!("cannot stat {}", path.display()), e))?;
        if meta.file_type().is_symlink() {
            return Err(CaptureError::SymlinkNotAllowed(path.to_path_buf()));
        }
        if !meta.is_file() {
            return Err(CaptureError::InvalidManifest(format!(
                "{} is not a regular file",
                path.display()
            )));
        }
        if meta.len() > MAX_MANIFEST_BYTES {
            return Err(CaptureError::FileTooLarge {
                path: path.to_path_buf(),
                limit: MAX_MANIFEST_BYTES,
            });
        }
        let mut file = File::open(path)
            .map_err(|e| CaptureError::io(format!("cannot open {}", path.display()), e))?;
        let mut buf = Vec::with_capacity(meta.len() as usize);
        file.by_ref()
            .take(MAX_MANIFEST_BYTES + 1)
            .read_to_end(&mut buf)
            .map_err(|e| CaptureError::io(format!("cannot read {}", path.display()), e))?;
        if buf.len() as u64 > MAX_MANIFEST_BYTES {
            return Err(CaptureError::FileTooLarge {
                path: path.to_path_buf(),
                limit: MAX_MANIFEST_BYTES,
            });
        }
        String::from_utf8(buf).map_err(|_| {
            CaptureError::InvalidManifest(format!("{} is not valid UTF-8", path.display()))
        })
    }

    /// Parses and validates `capture.toml` source text.
    ///
    /// # Errors
    /// Returns [`CaptureError::InvalidManifest`] if parsing or any invariant fails.
    pub fn parse(text: &str) -> Result<Self, CaptureError> {
        let raw: RawManifest = toml::from_str(text)
            .map_err(|e| CaptureError::InvalidManifest(format!("TOML parse error: {e}")))?;

        let toolchain = validate_toolchain(raw.toolchain)?;
        if raw.capture.is_empty() {
            return Err(CaptureError::InvalidManifest(
                "manifest must declare at least one [capture.<name>] entry".into(),
            ));
        }

        let mut captures = BTreeMap::new();
        for (name, spec) in raw.capture {
            validate_capture_name(&name)?;
            let validated = validate_capture(&name, spec)?;
            captures.insert(name, validated);
        }

        for spec in captures.values() {
            if let Some(target) = &spec.compare_to {
                if target == &spec.name {
                    return Err(CaptureError::InvalidManifest(format!(
                        "capture `{}` cannot set compare_to to itself",
                        spec.name
                    )));
                }
                let Some(other) = captures.get(target) else {
                    return Err(CaptureError::InvalidManifest(format!(
                        "capture `{}` references unknown compare_to target `{target}`",
                        spec.name
                    )));
                };
                if !spec.check_only || !other.split_files || other.check_only {
                    return Err(CaptureError::InvalidManifest(format!(
                        "capture `{}`: compare_to requires a check_only capture and a committed split target",
                        spec.name
                    )));
                }
            }
        }

        Ok(Self {
            toolchain,
            captures,
        })
    }

    /// Returns a capture spec by name.
    ///
    /// # Errors
    /// Returns [`CaptureError::UnknownCapture`] if `name` is not declared.
    pub fn capture(&self, name: &str) -> Result<&CaptureSpec, CaptureError> {
        self.captures
            .get(name)
            .ok_or_else(|| CaptureError::UnknownCapture(name.to_owned()))
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawManifest {
    toolchain: RawToolchain,
    capture: BTreeMap<String, RawCapture>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawToolchain {
    charon_version: String,
    rust_toolchain: String,
    aeneas_version: String,
    charon_sha256: String,
    charon_driver_sha256: String,
    aeneas_sha256: String,
    aeneas_zstd_sha256: String,
    aeneas_gmp_sha256: String,
    rustc_sha256: String,
    rustc_driver_file: String,
    rustc_driver_sha256: String,
    #[serde(default)]
    rust_llvm_sha256: BTreeMap<String, String>,
    rust_sysroot_rlibs_sha256: String,
    rust_src_sha256: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawSharedProvider {
    lean_file: String,
    import: String,
    namespace: String,
    prefixes: Vec<String>,
    #[serde(default)]
    order: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawCapture {
    #[serde(default)]
    mode: CaptureMode,
    source: String,
    #[serde(default)]
    extra_sources: Vec<String>,
    crate_name: String,
    edition: String,
    leaf_module: Option<String>,
    #[serde(default)]
    leaf_modules: Vec<String>,
    #[serde(default)]
    cfg_features: Vec<String>,
    #[serde(default)]
    allow_lints: Vec<String>,
    start_from: Vec<String>,
    #[serde(default)]
    opaque: Vec<String>,
    #[serde(default)]
    include: Vec<String>,
    namespace: String,
    subdir: String,
    lean_file: Option<String>,
    split_files: Option<bool>,
    #[serde(default)]
    all_computable: bool,
    #[serde(default)]
    check_only: bool,
    compare_to: Option<String>,
    #[serde(default)]
    strip_trailing_blanks: bool,
    #[serde(default)]
    remove_unused_clauses: bool,
    #[serde(default)]
    no_dedup_serialized_ast: bool,
    omit_discriminants: Option<usize>,
    expand_discriminant: Option<String>,
    shared_provider: Option<RawSharedProvider>,
    #[serde(default)]
    verify_profiles: bool,
}

fn validate_toolchain(raw: RawToolchain) -> Result<ToolchainPins, CaptureError> {
    if raw.charon_version.trim().is_empty()
        || raw.rust_toolchain.trim().is_empty()
        || raw.aeneas_version.trim().is_empty()
    {
        return Err(CaptureError::InvalidManifest(
            "toolchain version strings must be non-empty".into(),
        ));
    }
    validate_single_filename("rustc_driver_file", &raw.rustc_driver_file)?;
    let mut rust_llvm_sha256 = BTreeMap::new();
    if raw.rust_llvm_sha256.len() > 8 {
        return Err(CaptureError::InvalidManifest(
            "too many LLVM runtime libraries".into(),
        ));
    }
    for (name, digest) in raw.rust_llvm_sha256 {
        validate_single_filename("rust_llvm_sha256", &name)?;
        if !name.starts_with("libLLVM")
            || !name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_'))
        {
            return Err(CaptureError::InvalidManifest(format!(
                "invalid LLVM library name {name:?}"
            )));
        }
        rust_llvm_sha256.insert(name, Sha256Hex::parse("rust_llvm_sha256", &digest)?);
    }
    Ok(ToolchainPins {
        rust_llvm_sha256,
        charon_version: raw.charon_version,
        rust_toolchain: raw.rust_toolchain,
        aeneas_version: raw.aeneas_version,
        charon_sha256: Sha256Hex::parse("charon_sha256", &raw.charon_sha256)?,
        charon_driver_sha256: Sha256Hex::parse("charon_driver_sha256", &raw.charon_driver_sha256)?,
        aeneas_sha256: Sha256Hex::parse("aeneas_sha256", &raw.aeneas_sha256)?,
        aeneas_zstd_sha256: Sha256Hex::parse("aeneas_zstd_sha256", &raw.aeneas_zstd_sha256)?,
        aeneas_gmp_sha256: Sha256Hex::parse("aeneas_gmp_sha256", &raw.aeneas_gmp_sha256)?,
        rustc_sha256: Sha256Hex::parse("rustc_sha256", &raw.rustc_sha256)?,
        rustc_driver_file: raw.rustc_driver_file,
        rustc_driver_sha256: Sha256Hex::parse("rustc_driver_sha256", &raw.rustc_driver_sha256)?,
        rust_sysroot_rlibs_sha256: Sha256Hex::parse(
            "rust_sysroot_rlibs_sha256",
            &raw.rust_sysroot_rlibs_sha256,
        )?,
        rust_src_sha256: raw
            .rust_src_sha256
            .as_deref()
            .map(|s| Sha256Hex::parse("rust_src_sha256", s))
            .transpose()?,
    })
}

fn validate_capture(name: &str, raw: RawCapture) -> Result<CaptureSpec, CaptureError> {
    validate_relative_path(&format!("capture.{name}.source"), &raw.source)?;
    for extra in &raw.extra_sources {
        validate_relative_path(&format!("capture.{name}.extra_sources"), extra)?;
    }
    validate_identifier(
        &format!("capture.{name}.crate_name"),
        &raw.crate_name,
        false,
    )?;
    if !matches!(raw.edition.as_str(), "2021" | "2024") {
        return Err(CaptureError::InvalidManifest(format!(
            "capture.{name}.edition must be \"2021\" or \"2024\", got {:?}",
            raw.edition
        )));
    }
    match (
        raw.mode,
        raw.leaf_module.as_deref(),
        raw.leaf_modules.is_empty(),
    ) {
        (CaptureMode::Leaf, Some(module), true) => {
            validate_leaf_module(&format!("capture.{name}.leaf_module"), module)?;
            if !module.contains("::") && Path::new(&raw.source) == Path::new("leaf_root.rs") {
                return Err(CaptureError::InvalidManifest(format!(
                    "capture.{name}: source collides with leaf_root.rs"
                )));
            }
            if !raw.extra_sources.is_empty() {
                return Err(CaptureError::InvalidManifest(format!(
                    "capture.{name}: extra_sources requires leaf_modules"
                )));
            }
        }
        (CaptureMode::Leaf, None, false) => {
            let mut staged = BTreeSet::from([Path::new("src/lib.rs")]);
            for path in std::iter::once(&raw.source).chain(&raw.extra_sources) {
                if !staged.insert(Path::new(path)) {
                    return Err(CaptureError::InvalidManifest(format!(
                        "capture.{name}: conflicting staged path {path}"
                    )));
                }
            }
            let mut leaves = BTreeSet::new();
            let mut parents = BTreeSet::new();
            for module in &raw.leaf_modules {
                validate_leaf_module(&format!("capture.{name}.leaf_modules"), module)?;
                if let Some((parent, _)) = module.split_once("::") {
                    parents.insert(parent);
                }
                if !leaves.insert(module.as_str()) {
                    return Err(CaptureError::InvalidManifest(format!(
                        "capture.{name}: duplicate leaf {module}"
                    )));
                }
            }
            if let Some(parent) = parents.intersection(&leaves).next() {
                return Err(CaptureError::InvalidManifest(format!(
                    "capture.{name}: {parent} is both a leaf and a parent"
                )));
            }
            if !leaves.iter().any(|leaf| {
                let base = Path::new("src").join(leaf.replace("::", "/"));
                let source = Path::new(&raw.source);
                source == base.with_extension("rs") || source == base.join("mod.rs")
            }) {
                return Err(CaptureError::InvalidManifest(format!(
                    "capture.{name}: source must define a declared leaf module"
                )));
            }
        }
        (CaptureMode::Leaf, Some(_), false) => {
            return Err(CaptureError::InvalidManifest(format!(
                "capture.{name}: cannot set both leaf_module and leaf_modules"
            )));
        }
        (CaptureMode::Leaf, None, true) => {
            return Err(CaptureError::InvalidManifest(format!(
                "capture.{name}: mode = \"leaf\" requires leaf_module or leaf_modules"
            )));
        }
        (CaptureMode::Direct, Some(_), _) | (CaptureMode::Direct, _, false) => {
            return Err(CaptureError::InvalidManifest(format!(
                "capture.{name}: leaf_module/leaf_modules are only valid when mode = \"leaf\""
            )));
        }
        (CaptureMode::Direct, None, true) => {
            if !raw.extra_sources.is_empty() {
                return Err(CaptureError::InvalidManifest(format!(
                    "capture.{name}: extra_sources is only valid when mode = \"leaf\""
                )));
            }
        }
    }
    for feature in &raw.cfg_features {
        validate_identifier(&format!("capture.{name}.cfg_features"), feature, true)?;
    }
    for lint in &raw.allow_lints {
        validate_identifier(&format!("capture.{name}.allow_lints"), lint, true)?;
    }
    if raw.start_from.is_empty() {
        return Err(CaptureError::InvalidManifest(format!(
            "capture.{name}.start_from must be non-empty"
        )));
    }
    for item in &raw.start_from {
        validate_charon_pattern(&format!("capture.{name}.start_from"), item)?;
    }
    for item in &raw.opaque {
        validate_charon_pattern(&format!("capture.{name}.opaque"), item)?;
    }
    for item in &raw.include {
        validate_charon_pattern(&format!("capture.{name}.include"), item)?;
    }
    validate_lean_namespace(&format!("capture.{name}.namespace"), &raw.namespace)?;
    validate_relative_path(&format!("capture.{name}.subdir"), &raw.subdir)?;

    if let Some(lean_file) = raw.lean_file.as_deref() {
        validate_single_filename(&format!("capture.{name}.lean_file"), lean_file)?;
        if !lean_file.ends_with(".lean") {
            return Err(CaptureError::InvalidManifest(format!(
                "capture.{name}.lean_file must end with .lean"
            )));
        }
    }
    let split_files = raw.split_files.unwrap_or(raw.lean_file.is_none());
    if split_files && raw.lean_file.is_some() {
        return Err(CaptureError::InvalidManifest(format!(
            "capture.{name}: split_files = true cannot be combined with lean_file"
        )));
    }
    if !split_files && raw.lean_file.is_none() {
        return Err(CaptureError::InvalidManifest(format!(
            "capture.{name}: split_files = false requires lean_file"
        )));
    }
    if raw.compare_to.is_some() && !split_files {
        return Err(CaptureError::InvalidManifest(format!(
            "capture.{name}: compare_to requires split_files = true"
        )));
    }
    if split_files && (raw.omit_discriminants.is_some() || raw.expand_discriminant.is_some()) {
        return Err(CaptureError::InvalidManifest(format!(
            "capture.{name}: discriminant processing requires single-file output"
        )));
    }
    if matches!(raw.omit_discriminants, Some(0)) {
        return Err(CaptureError::InvalidManifest(format!(
            "capture.{name}: omit_discriminants must be positive when set"
        )));
    }
    if let Some(ref ty) = raw.expand_discriminant {
        validate_identifier(&format!("capture.{name}.expand_discriminant"), ty, false)?;
        if raw.omit_discriminants.is_some() {
            return Err(CaptureError::InvalidManifest(format!(
                "capture.{name}: cannot combine expand_discriminant with omit_discriminants"
            )));
        }
    }
    let shared_provider = match raw.shared_provider {
        Some(sp) => {
            if split_files {
                return Err(CaptureError::InvalidManifest(format!(
                    "capture.{name}: shared_provider requires single-file output (split_files = false)"
                )));
            }
            validate_relative_path(
                &format!("capture.{name}.shared_provider.lean_file"),
                &sp.lean_file,
            )?;
            validate_lean_namespace(
                &format!("capture.{name}.shared_provider.import"),
                &sp.import,
            )?;
            validate_lean_namespace(
                &format!("capture.{name}.shared_provider.namespace"),
                &sp.namespace,
            )?;
            if sp.prefixes.is_empty() {
                return Err(CaptureError::InvalidManifest(format!(
                    "capture.{name}.shared_provider.prefixes must be non-empty"
                )));
            }
            for prefix in &sp.prefixes {
                if prefix.is_empty()
                    || !prefix
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.'))
                {
                    return Err(CaptureError::InvalidManifest(format!(
                        "capture.{name}.shared_provider.prefixes has invalid prefix `{prefix}`"
                    )));
                }
            }
            for decl in &sp.order {
                if decl.is_empty()
                    || !decl
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.'))
                {
                    return Err(CaptureError::InvalidManifest(format!(
                        "capture.{name}.shared_provider.order has invalid declaration `{decl}`"
                    )));
                }
            }
            Some(SharedProviderSpec {
                lean_file: sp.lean_file,
                import: sp.import,
                namespace: sp.namespace,
                prefixes: sp.prefixes,
                order: sp.order,
            })
        }
        None => None,
    };

    Ok(CaptureSpec {
        name: name.to_owned(),
        mode: raw.mode,
        source: raw.source,
        extra_sources: raw.extra_sources,
        crate_name: raw.crate_name,
        edition: raw.edition,
        leaf_module: raw.leaf_module,
        leaf_modules: raw.leaf_modules,
        cfg_features: raw.cfg_features,
        allow_lints: raw.allow_lints,
        start_from: raw.start_from,
        opaque: raw.opaque,
        include: raw.include,
        namespace: raw.namespace,
        subdir: raw.subdir,
        lean_file: raw.lean_file,
        split_files,
        all_computable: raw.all_computable,
        check_only: raw.check_only,
        compare_to: raw.compare_to,
        strip_trailing_blanks: raw.strip_trailing_blanks,
        remove_unused_clauses: raw.remove_unused_clauses,
        no_dedup_serialized_ast: raw.no_dedup_serialized_ast,
        omit_discriminants: raw.omit_discriminants,
        expand_discriminant: raw.expand_discriminant,
        shared_provider,
        verify_profiles: raw.verify_profiles,
    })
}

fn validate_charon_pattern(field: &str, value: &str) -> Result<(), CaptureError> {
    if value.is_empty() || value.starts_with('-') || value.bytes().any(|b| b.is_ascii_control()) {
        return Err(CaptureError::InvalidManifest(format!(
            "{field} contains invalid item pattern `{value}`"
        )));
    }
    Ok(())
}

fn validate_relative_path(field: &str, value: &str) -> Result<(), CaptureError> {
    if value.is_empty() || value.starts_with('/') || value.contains('\\') {
        return Err(CaptureError::InvalidManifest(format!(
            "{field} must be a non-empty relative path without backslashes: `{value}`"
        )));
    }
    let mut saw_normal = false;
    for comp in Path::new(value).components() {
        match comp {
            Component::Normal(_) => saw_normal = true,
            _ => {
                return Err(CaptureError::InvalidManifest(format!(
                    "{field} contains disallowed path component: `{value}`"
                )));
            }
        }
    }
    if !saw_normal {
        return Err(CaptureError::InvalidManifest(format!(
            "{field} must contain at least one path segment"
        )));
    }
    Ok(())
}

fn validate_single_filename(field: &str, value: &str) -> Result<(), CaptureError> {
    if value.is_empty()
        || value.contains('/')
        || value.contains('\\')
        || value == "."
        || value == ".."
    {
        return Err(CaptureError::InvalidManifest(format!(
            "{field} must be a single plain filename: `{value}`"
        )));
    }
    Ok(())
}

fn validate_leaf_module(field: &str, value: &str) -> Result<(), CaptureError> {
    if value.is_empty() {
        return Err(CaptureError::InvalidManifest(format!(
            "{field} must be non-empty"
        )));
    }
    let segments: Vec<&str> = value.split("::").collect();
    if segments.len() > 2 {
        return Err(CaptureError::InvalidManifest(format!(
            "{field} supports at most two module segments (`mod` or `outer::inner`): `{value}`"
        )));
    }
    for segment in segments {
        validate_identifier(field, segment, false)?;
    }
    Ok(())
}

fn validate_lean_namespace(field: &str, value: &str) -> Result<(), CaptureError> {
    if value.is_empty() {
        return Err(CaptureError::InvalidManifest(format!(
            "{field} must be non-empty"
        )));
    }
    for segment in value.split('.') {
        validate_identifier(field, segment, false)?;
    }
    Ok(())
}

pub(crate) fn validate_capture_name(name: &str) -> Result<(), CaptureError> {
    validate_identifier("capture name", name, true)
}

fn validate_identifier(field: &str, value: &str, allow_hyphen: bool) -> Result<(), CaptureError> {
    let valid = !value.is_empty()
        && value
            .bytes()
            .next()
            .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && value
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || (allow_hyphen && b == b'-'));
    if !valid {
        return Err(CaptureError::InvalidManifest(format!(
            "{field} has invalid identifier `{value}`"
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const SAMPLE_TOOLCHAIN: &str = r#"
[toolchain]
charon_version = "0.1.232"
rust_toolchain = "nightly-2026-06-01"
aeneas_version = "aeneas daa85d7e"
charon_sha256 = "01fcfbd1992682f9630481f1197f347c9807dc0793002b6a6506754962ff4803"
charon_driver_sha256 = "e67ae13134fe4910773fad87282538addcb1bec62161fb32eb75a11beb0c832c"
aeneas_sha256 = "7aeaec510f3a5406c75e42433184e14b1c9932332fd93ab58e6263132be5970f"
aeneas_zstd_sha256 = "e2847c4613b386683c234913ae3b7b04299254096caf7616e3b3cd9bb97a39ab"
aeneas_gmp_sha256 = "1bb9184824b82f40bd50279634290d6cbdf9c1a371c045c7b10815e7955cd696"
rustc_sha256 = "04088540fd121c2e83ba99d00050127bc6087f9bbe3776934982b69dbd11f677"
rustc_driver_file = "librustc_driver-cddc585b497d1e17.dylib"
rustc_driver_sha256 = "8c1a33c3195c77d750bcf74b8fa674db876eb0628527b69c88c65a13db704b83"
rust_sysroot_rlibs_sha256 = "c534c560b1046a0a15b61a71f8949916034f7af27996c65ee98d6b014c8a7413"
"#;

    #[test]
    fn disallows_duplicate_or_conflicting_leaves() {
        for leaves in [
            r#""a","a""#,
            r#""a::x","a::x""#,
            r#""a","a::x""#,
            r#""a::x","a""#,
        ] {
            let text = format!(
                r#"{SAMPLE_TOOLCHAIN}
[capture.probe]
mode="leaf"
leaf_modules=[{leaves}]
source="src/a/x.rs"
crate_name="demo"
edition="2024"
start_from=["crate::f"]
namespace="A"
subdir="A"
"#
            );
            assert!(CaptureManifest::parse(&text).is_err(), "{leaves}");
        }
    }

    #[test]
    fn llvm_pins_require_exact_runtime_filenames_and_digests() {
        let raw = |name: &str, hash: &str| {
            format!(
                "{SAMPLE_TOOLCHAIN}\n[toolchain.rust_llvm_sha256]\n'{name}'='{hash}'\n[capture.demo]\nsource='src/lib.rs'\ncrate_name='demo'\nedition='2024'\nstart_from=['crate::f']\nnamespace='A'\nsubdir='A'"
            )
        };
        let digest = "a".repeat(64);
        let name = "libLLVM.so.22.1-rust-1.98.0-nightly";
        assert_eq!(
            CaptureManifest::parse(&raw(name, &digest))
                .unwrap()
                .toolchain
                .rust_llvm_sha256[name]
                .as_str(),
            digest
        );
        assert!(CaptureManifest::parse(&raw(name, "bad")).is_err());
        for bad in ["libLLVM/other", "../libLLVM.so", "libc.so.6"] {
            assert!(CaptureManifest::parse(&raw(bad, &digest)).is_err());
        }
    }

    #[test]
    fn a_later_check_only_target_invalidates_the_whole_write_selection() {
        use crate::capture::extract::{CaptureAction, validate_selection};
        let target = |name, check| {
            format!(
                r#"
[capture.{name}]
source="src/lib.rs"
crate_name="demo"
edition="2024"
start_from=["crate::f"]
namespace="A"
subdir="{name}"
check_only={check}
"#
            )
        };
        let text = format!(
            "{SAMPLE_TOOLCHAIN}{}{}",
            target("first", false),
            target("second", true)
        );
        let manifest = CaptureManifest::parse(&text).unwrap();
        let specs = manifest.captures.values().cloned().collect::<Vec<_>>();
        assert!(validate_selection(&manifest, &specs, CaptureAction::Check).is_ok());
        assert!(
            matches!(validate_selection(&manifest, &specs, CaptureAction::Write), Err(CaptureError::CheckFailed{capture,..}) if capture=="second")
        );
    }

    #[test]
    fn multi_leaf_primary_source_is_part_of_the_wrapper() {
        for name in ["Demo", "_kernel"] {
            let text = format!(
                r#"{SAMPLE_TOOLCHAIN}
[capture.{name}]
mode="leaf"
leaf_modules=["a::x","b"]
source="src/a/x.rs"
extra_sources=["src/b.rs"]
crate_name="demo"
edition="2024"
start_from=["crate::a::x::f"]
namespace="A"
subdir="A"
"#
            );
            let manifest = CaptureManifest::parse(&text).unwrap();
            let suites = crate::verify::VerifyManifest::parse(
                &format!("[suite.test]\ncaptures=['{name}']"),
                Path::new("verify.toml"),
            )
            .unwrap();
            assert_eq!(
                manifest.capture(name).unwrap().name,
                suites.suite("test").unwrap().captures[0]
            );
            for bad in ["src/lib.rs", "src/unselected.rs", "src/b.rs"] {
                assert!(CaptureManifest::parse(&text.replace("src/a/x.rs", bad)).is_err());
            }
            assert!(CaptureManifest::parse(&text.replace("src/b.rs", "src/lib.rs")).is_err());
        }
    }

    #[test]
    fn parses_direct_leaf_and_single_file_captures() {
        let toml = format!(
            r#"{SAMPLE_TOOLCHAIN}
[capture.leaf-one]
mode = "leaf"
source = "crates/arith/src/kernel.rs"
crate_name = "demo"
edition = "2024"
leaf_module = "kernel"
start_from = ["crate::kernel::check"]
namespace = "DemoLeaf"
subdir = "Demo/Leaf"

[capture.direct-check]
mode = "direct"
source = "crates/arith/src/lib.rs"
crate_name = "demo_arith"
edition = "2024"
start_from = ["crate::kernel::check"]
namespace = "DemoDirect"
subdir = "Demo/Direct"
check_only = true
compare_to = "leaf-one"

[capture.single]
source = "src/lib.rs"
crate_name = "demo"
edition = "2024"
cfg_features = ["default", "cert-curl"]
start_from = ["crate::sum::exceeds"]
namespace = "DemoSingle"
subdir = "Demo"
lean_file = "SingleSource.lean"
strip_trailing_blanks = true
"#
        );
        let parsed = CaptureManifest::parse(&toml).unwrap();
        assert_eq!(parsed.captures.len(), 3);
        assert_eq!(parsed.capture("leaf-one").unwrap().mode, CaptureMode::Leaf);
        assert!(parsed.capture("leaf-one").unwrap().split_files);
        for transform in ["omit_discriminants = 1", "expand_discriminant = 'Tag'"] {
            let invalid = toml.replace("mode = \"leaf\"", &format!("mode = \"leaf\"\n{transform}"));
            assert!(CaptureManifest::parse(&invalid).is_err());
        }
        let mut other = parsed.toolchain.clone();
        other.rust_toolchain.push_str("-other");
        assert!(super::super::toolchain::require_matching_pins(&parsed.toolchain, &other).is_err());
        assert!(parsed.capture("direct-check").unwrap().check_only);
        for bad in [
            toml.replace("check_only = true", "check_only = false"),
            toml.replace(
                "subdir = \"Demo/Leaf\"",
                "subdir = \"Demo/Leaf\"\ncheck_only = true",
            ),
            toml.replace("compare_to = \"leaf-one\"", "compare_to = \"single\""),
        ] {
            assert!(CaptureManifest::parse(&bad).is_err());
        }
        let scratch = crate::capture::toolchain::ScratchDir::create("compare", false).unwrap();
        let dir = scratch.path().join("proofs/Demo/Leaf");
        fs::create_dir_all(&dir).unwrap();
        let mut generated = BTreeMap::new();
        for leaf in ["Types.lean", "Funs.lean"] {
            let bytes = b"def x := true\n".to_vec();
            fs::write(dir.join(leaf), &bytes).unwrap();
            generated.insert(leaf.to_owned(), bytes);
        }
        let compare = || {
            crate::capture::compare::compare_split_outputs(
                scratch.path(),
                parsed.capture("direct-check").unwrap(),
                parsed.capture("leaf-one").unwrap(),
                &generated,
            )
        };
        compare().unwrap();
        fs::write(dir.join("Funs.lean"), "def x := false\n").unwrap();
        assert!(matches!(compare(), Err(CaptureError::CheckFailed { .. })));
        assert!(!parsed.capture("single").unwrap().split_files);
        assert!(parsed.capture("single").unwrap().strip_trailing_blanks);
    }

    #[test]
    fn rejects_path_traversal_bad_digest_and_contradictory_modes() {
        let bad_path = format!(
            r#"{SAMPLE_TOOLCHAIN}
[capture.bad]
source = "../escape.rs"
crate_name = "demo"
edition = "2024"
start_from = ["crate::f"]
namespace = "Demo"
subdir = "Demo"
"#
        );
        assert!(CaptureManifest::parse(&bad_path).is_err());

        let bad_split = format!(
            r#"{SAMPLE_TOOLCHAIN}
[capture.bad]
source = "src/lib.rs"
crate_name = "demo"
edition = "2024"
start_from = ["crate::f"]
namespace = "Demo"
subdir = "Demo"
split_files = true
lean_file = "Out.lean"
"#
        );
        assert!(CaptureManifest::parse(&bad_split).is_err());

        let bad_compare = format!(
            r#"{SAMPLE_TOOLCHAIN}
[capture.bad]
source = "src/lib.rs"
crate_name = "demo"
edition = "2024"
start_from = ["crate::f"]
namespace = "Demo"
subdir = "Demo"
compare_to = "missing"
"#
        );
        assert!(CaptureManifest::parse(&bad_compare).is_err());

        for bad_ns in [".Demo", "Demo.", "Demo..Sub", "Demo-Bad"] {
            let text = format!(
                r#"{SAMPLE_TOOLCHAIN}
[capture.bad]
source = "src/lib.rs"
crate_name = "demo"
edition = "2024"
start_from = ["crate::f"]
namespace = "{bad_ns}"
subdir = "Demo"
"#
            );
            assert!(
                CaptureManifest::parse(&text).is_err(),
                "expected {bad_ns} to fail"
            );
        }
    }

    #[test]
    fn parses_dotted_namespace_allow_lints_and_verify_profiles() {
        let toml = format!(
            r#"{SAMPLE_TOOLCHAIN}
[capture.transverse]
source = "src/transfer_kernel.rs"
crate_name = "mhd"
edition = "2024"
allow_lints = ["dead_code"]
start_from = ["crate::transverse_slots"]
namespace = "Mhd.Generated"
subdir = "Mhd/Generated"
lean_file = "TransverseSlots.lean"
verify_profiles = true
"#
        );
        let parsed = CaptureManifest::parse(&toml).unwrap();
        let spec = parsed.capture("transverse").unwrap();
        assert_eq!(spec.namespace, "Mhd.Generated");
        assert_eq!(spec.allow_lints, vec!["dead_code"]);
        assert!(spec.verify_profiles);
        assert!(!spec.split_files);
    }

    #[test]
    fn toolchain_pins_diff_and_display_are_deterministic() {
        let toml = format!(
            r#"{SAMPLE_TOOLCHAIN}
[capture.demo]
source = "src/lib.rs"
crate_name = "demo"
edition = "2024"
start_from = ["crate::f"]
namespace = "Demo"
subdir = "Demo"
lean_file = "Demo.lean"
"#
        );
        let parsed = CaptureManifest::parse(&toml).unwrap();
        let base = parsed.toolchain;
        assert!(base.diff(&base).is_empty());
        assert_eq!(base.charon_sha256.to_string(), base.charon_sha256.as_str());

        let mut modified = base.clone();
        modified.charon_version = "0.1.999".to_owned();
        modified.aeneas_sha256 = Sha256Hex::parse("aeneas_sha256", &"f".repeat(64)).unwrap();
        assert_eq!(
            base.diff(&modified),
            vec!["charon_version", "aeneas_sha256"]
        );

        let serialized = serde_json::to_value(&base).unwrap();
        assert_eq!(
            serialized["charon_sha256"].as_str(),
            Some(base.charon_sha256.as_str())
        );
    }
}
