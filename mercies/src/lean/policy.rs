//! Declarative monotone import-boundary policy evaluator over [`Graph`].
//!
//! Directly implements the antitone policy shapes formalized in
//! `proofs/tools/boundary-policy/Model.lean`:
//!
//! 1. **Lanes**: each source in a lane's domain may directly import only targets
//!    whose class the lane allows (plus explicit per-edge exceptions).
//! 2. **Direct-edge bans (`no_edge`)**: no edge from a matching source class to
//!    a matching target class, outside declared exceptions (covering research
//!    isolation, control isolation, and Aeneas-provenance rules).
//! 3. **Reachability / guarded-path bans (`no_path`)**: no path from a root set
//!    (such as public Lake anchors or explicit module prefixes) to a forbidden
//!    target set, optionally stopping expansion at declared guard nodes.
//!
//! Every rule here is antitone under edge removal: deleting an import never
//! introduces a policy violation.

use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    fmt,
    str::FromStr,
};

use super::{
    aeneas,
    graph::{Graph, Node, NodeId, NodeSet},
    lake::{LakeError, StandIn},
    name::ModuleName,
    quote::{DETAIL, quote},
    roots::ModuleSet,
    trust::{self, TrustKind},
    workspace::Origin,
};

/// Maximum byte length allowed for a policy rule, class, lane, package, or
/// suffix identifier.
pub const MAX_POLICY_NAME: usize = 256;

const SELECTOR_KEYS: &[&str] = &[
    "origin",
    "packages",
    "prefixes",
    "modules",
    "suffix",
    "generated",
    "exclude_prefixes",
    "exclude_modules",
];

/// Origin filter for matching graph nodes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OriginMatch {
    /// Any node origin.
    Any,
    /// Workspace modules only.
    Workspace,
    /// Lean toolchain (`Init`, `Lean`, `Std`, `Lake`, ...).
    Core,
    /// Any pinned Lake package, or specific package names.
    Package(Vec<String>),
}

/// A predicate matching module nodes of a [`Graph`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Selector {
    /// Optional origin constraint.
    pub origin: Option<OriginMatch>,
    /// Matches a module if it equals or lies under any of these prefixes.
    pub prefixes: Vec<ModuleName>,
    /// Matches a module if it equals any of these exact module names.
    pub modules: Vec<ModuleName>,
    /// Matches a module if its last component ends with this suffix (e.g. `"Examples"`).
    pub suffix: Option<String>,
    /// Optional filter on Aeneas generated provenance.
    pub generated: Option<bool>,
    /// Excludes modules equal to or under any of these prefixes.
    pub exclude_prefixes: Vec<ModuleName>,
    /// Excludes these exact module names.
    pub exclude_modules: Vec<ModuleName>,
}

impl Selector {
    /// Whether `node` matches this selector. Loose files never match a module selector.
    #[must_use]
    pub fn matches(&self, node: &Node) -> bool {
        let Node::Module {
            name,
            origin,
            provenance,
        } = node
        else {
            return false;
        };
        if let Some(expected) = &self.origin {
            let ok = match (expected, origin) {
                (OriginMatch::Any, _)
                | (OriginMatch::Workspace, Origin::Workspace)
                | (OriginMatch::Core, Origin::Core) => true,
                (OriginMatch::Package(names), Origin::Package(pkg)) => {
                    names.is_empty() || names.iter().any(|n| n == pkg)
                }
                _ => false,
            };
            if !ok {
                return false;
            }
        }
        if let Some(want_gen) = self.generated
            && provenance.is_some() != want_gen
        {
            return false;
        }
        if !self.prefixes.is_empty() || !self.modules.is_empty() {
            let hit = self.prefixes.iter().any(|p| name.is_within(p))
                || self.modules.iter().any(|m| name == m);
            if !hit {
                return false;
            }
        }
        if let Some(suffix) = &self.suffix {
            let last = name.components().last().unwrap_or("");
            if !last.ends_with(suffix.as_str()) {
                return false;
            }
        }
        !(self.exclude_prefixes.iter().any(|p| name.is_within(p))
            || self.exclude_modules.iter().any(|m| name == m))
    }

    /// The bitset of nodes in `graph` matching this selector.
    #[must_use]
    pub fn select(&self, graph: &Graph) -> NodeSet {
        let mut set = NodeSet::new(graph.len());
        for id in graph.ids() {
            if let Some(node) = graph.node(id)
                && self.matches(node)
            {
                set.insert(id);
            }
        }
        set
    }
}

/// An explicit edge exception `(from, to)` by exact module name.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct EdgeException {
    /// Source module name.
    pub from: ModuleName,
    /// Target module name.
    pub to: ModuleName,
}

/// A named target class, evaluated in declaration order (first match wins).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClassRule {
    /// Class identifier.
    pub name: String,
    /// Node selector for members of this class.
    pub selector: Selector,
}

/// A source lane restricting direct imports to an allowed set of target classes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LaneRule {
    /// Lane identifier.
    pub name: String,
    /// Source modules assigned to this lane (evaluated in declaration order; first match wins).
    pub selector: Selector,
    /// Target class names directly importable from this lane.
    pub allows: BTreeSet<String>,
    /// Specific `(from, to)` edge exceptions admitted for this lane.
    pub exceptions: BTreeSet<EdgeException>,
}

/// A direct-edge prohibition: no edge from `from` to `to` outside exceptions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoEdgeRule {
    /// Rule identifier.
    pub name: String,
    /// Forbidden source set.
    pub from: Selector,
    /// Forbidden target set.
    pub to: Selector,
    /// Optional source selector exempted from this rule (e.g. controls importing controls).
    pub except_from: Option<Selector>,
    /// Whether public Lake anchors are exempted as sources.
    pub allow_anchors: bool,
    /// Explicit `(from, to)` edges exempted from this rule.
    pub exceptions: BTreeSet<EdgeException>,
}

/// A reachability / guarded-path prohibition (`noPath` / `Guarded`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoPathRule {
    /// Rule identifier.
    pub name: String,
    /// Whether the root set starts from Lake's public library anchors.
    pub from_anchors: bool,
    /// Optional additional/explicit root selector.
    pub from: Option<Selector>,
    /// Forbidden target selector.
    pub to: Selector,
    /// Optional guard selector: nodes matching `stop_at` are not expanded further.
    pub stop_at: Option<Selector>,
}

/// Selector-scoped exemption for one [`TrustKind`] inside `[trust]`.
///
/// Note that `generated = true` matches the in-file Aeneas marker banner
/// ([`super::aeneas::MARKER`]) and does not by itself authenticate provenance
/// unless paired with extraction verification such as `merci capture check`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrustAllowRule {
    /// Trust category exempted by this rule.
    pub kind: TrustKind,
    /// Modules exempted from `kind`.
    pub selector: Selector,
}

/// Static Lean proof-trust rules evaluated over workspace module sources.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TrustPolicy {
    /// Trust categories forbidden across workspace modules.
    pub forbidden: BTreeSet<TrustKind>,
    /// Selector-scoped per-kind exemptions.
    pub allow: Vec<TrustAllowRule>,
}

impl TrustPolicy {
    /// Whether this policy forbids `kind` by default.
    #[must_use]
    pub fn forbids(&self, kind: TrustKind) -> bool {
        self.forbidden.contains(&kind)
    }

    /// Whether any trust rule is enabled.
    #[must_use]
    pub fn is_active(&self) -> bool {
        !self.forbidden.is_empty()
    }

    /// Whether `node` is exempted from `kind` by any `[[trust.allow]]` rule.
    #[must_use]
    pub fn is_allowed(&self, kind: TrustKind, node: &Node) -> bool {
        self.allow
            .iter()
            .any(|rule| rule.kind == kind && rule.selector.matches(node))
    }
    /// Precomputes the bitmask of [`TrustKind`] categories that remain
    /// forbidden on `node` after applying `[[trust.allow]]` exemptions.
    #[must_use]
    pub fn effective_mask(&self, node: &Node) -> u8 {
        let mut mask = 0_u8;
        for kind in TrustKind::ALL {
            if self.forbids(kind) && !self.is_allowed(kind, node) {
                mask |= kind.bit();
            }
        }
        mask
    }
}

/// A declarative monotone boundary policy loaded from TOML.
#[derive(Clone, Debug, Default)]
pub struct Policy {
    /// Package `lakefile.lean` stand-ins keyed by Lake package name.
    pub stand_ins: BTreeMap<String, StandIn>,
    /// Ordered target classes (first matching class assigns a node's class;
    /// unmatched nodes receive class `"other"`).
    pub classes: Vec<ClassRule>,
    /// Ordered source lanes (first matching lane assigns a workspace module's lane).
    pub lanes: Vec<LaneRule>,
    /// Direct-edge bans (`no_edge`).
    pub no_edges: Vec<NoEdgeRule>,
    /// Reachability / guarded-path bans (`no_path`).
    pub no_paths: Vec<NoPathRule>,
    /// Whether unresolved (`Dangling`) imports on workspace modules are reported as violations.
    pub forbid_dangling: bool,
    /// Whether unread package modules (`Graph::unread`) are reported as violations.
    pub forbid_unread: bool,
    /// Optional static Lean proof-trust rules over workspace module sources.
    pub trust: TrustPolicy,
}

/// Why a boundary-policy TOML document was refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolicyError {
    /// Human-readable error message.
    pub message: String,
}

impl fmt::Display for PolicyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for PolicyError {}

fn err(message: impl Into<String>) -> PolicyError {
    PolicyError {
        message: message.into(),
    }
}

fn reject_unknown_keys(
    table: &toml::Table,
    allowed: &[&str],
    extra: &[&str],
    ctx: &str,
) -> Result<(), PolicyError> {
    for key in table.keys() {
        if !allowed.contains(&key.as_str()) && !extra.contains(&key.as_str()) {
            return Err(err(format!(
                "{ctx}: unknown key `{}`",
                quote(key, MAX_POLICY_NAME)
            )));
        }
    }
    Ok(())
}

fn validate_policy_name(raw: &str, ctx: &str) -> Result<String, PolicyError> {
    if raw.is_empty() || raw.len() > MAX_POLICY_NAME || raw.bytes().any(|b| b < 0x20 || b == 0x7f) {
        return Err(err(format!(
            "{ctx}: expected non-empty identifier up to {MAX_POLICY_NAME} bytes without control characters"
        )));
    }
    Ok(raw.to_owned())
}

fn req_name(table: &toml::Table, key: &str, ctx: &str) -> Result<String, PolicyError> {
    let raw = table
        .get(key)
        .and_then(toml::Value::as_str)
        .ok_or_else(|| err(format!("{ctx}.{key}: required string")))?;
    validate_policy_name(raw, &format!("{ctx}.{key}"))
}

fn opt_bool(table: &toml::Table, key: &str, ctx: &str, default: bool) -> Result<bool, PolicyError> {
    table.get(key).map_or(Ok(default), |v| {
        v.as_bool()
            .ok_or_else(|| err(format!("{ctx}.{key}: expected bool")))
    })
}

fn parse_module(raw: &str, context: &str) -> Result<ModuleName, PolicyError> {
    ModuleName::new(raw).map_err(|e| {
        err(format!(
            "{context}: invalid module `{}`: {e}",
            quote(raw, MAX_POLICY_NAME)
        ))
    })
}

fn opt_string_vec(table: &toml::Table, key: &str, ctx: &str) -> Result<Vec<String>, PolicyError> {
    let Some(val) = table.get(key) else {
        return Ok(Vec::new());
    };
    let arr = val
        .as_array()
        .ok_or_else(|| err(format!("{ctx}.{key}: expected array of strings")))?;
    arr.iter()
        .map(|item| {
            item.as_str()
                .map(str::to_owned)
                .ok_or_else(|| err(format!("{ctx}.{key}: expected string entry")))
        })
        .collect()
}

fn parse_name_vec(table: &toml::Table, key: &str, ctx: &str) -> Result<Vec<String>, PolicyError> {
    opt_string_vec(table, key, ctx)?
        .into_iter()
        .map(|s| validate_policy_name(&s, &format!("{ctx}.{key}")))
        .collect()
}

fn parse_module_vec(
    table: &toml::Table,
    key: &str,
    ctx: &str,
) -> Result<Vec<ModuleName>, PolicyError> {
    opt_string_vec(table, key, ctx)?
        .into_iter()
        .map(|s| parse_module(&s, &format!("{ctx}.{key}")))
        .collect()
}

fn parse_selector(
    table: &toml::Table,
    ctx: &str,
    extra_keys: &[&str],
) -> Result<Selector, PolicyError> {
    reject_unknown_keys(table, SELECTOR_KEYS, extra_keys, ctx)?;
    let origin = if let Some(val) = table.get("origin") {
        let s = val
            .as_str()
            .ok_or_else(|| err(format!("{ctx}.origin: expected string")))?;
        if s != "package" && table.contains_key("packages") {
            return Err(err(format!(
                "{ctx}.packages requires origin = \"package\" (got `{}`)",
                quote(s, MAX_POLICY_NAME)
            )));
        }
        match s {
            "any" => Some(OriginMatch::Any),
            "workspace" => Some(OriginMatch::Workspace),
            "core" => Some(OriginMatch::Core),
            "package" => Some(OriginMatch::Package(parse_name_vec(
                table, "packages", ctx,
            )?)),
            other => {
                return Err(err(format!(
                    "{ctx}.origin: unknown origin `{}`",
                    quote(other, MAX_POLICY_NAME)
                )));
            }
        }
    } else if table.contains_key("packages") {
        Some(OriginMatch::Package(parse_name_vec(
            table, "packages", ctx,
        )?))
    } else {
        None
    };
    let suffix = match table.get("suffix") {
        None => None,
        Some(v) => {
            let raw = v
                .as_str()
                .ok_or_else(|| err(format!("{ctx}.suffix: expected string")))?;
            Some(validate_policy_name(raw, &format!("{ctx}.suffix"))?)
        }
    };
    let generated = match table.get("generated") {
        None => None,
        Some(v) => Some(
            v.as_bool()
                .ok_or_else(|| err(format!("{ctx}.generated: expected bool")))?,
        ),
    };
    Ok(Selector {
        origin,
        prefixes: parse_module_vec(table, "prefixes", ctx)?,
        modules: parse_module_vec(table, "modules", ctx)?,
        suffix,
        generated,
        exclude_prefixes: parse_module_vec(table, "exclude_prefixes", ctx)?,
        exclude_modules: parse_module_vec(table, "exclude_modules", ctx)?,
    })
}

fn parse_exceptions(
    table: &toml::Table,
    key: &str,
    ctx: &str,
) -> Result<BTreeSet<EdgeException>, PolicyError> {
    let Some(val) = table.get(key) else {
        return Ok(BTreeSet::new());
    };
    let arr = val
        .as_array()
        .ok_or_else(|| err(format!("{ctx}.{key}: expected array of tables")))?;
    let mut out = BTreeSet::new();
    for (idx, item) in arr.iter().enumerate() {
        let entry_ctx = format!("{ctx}.{key}[{idx}]");
        let sub = item
            .as_table()
            .ok_or_else(|| err(format!("{entry_ctx}: expected table")))?;
        reject_unknown_keys(sub, &["from", "to"], &[], &entry_ctx)?;
        let from_raw = sub
            .get("from")
            .and_then(toml::Value::as_str)
            .ok_or_else(|| err(format!("{entry_ctx}.from: required string")))?;
        let to_raw = sub
            .get("to")
            .and_then(toml::Value::as_str)
            .ok_or_else(|| err(format!("{entry_ctx}.to: required string")))?;
        let _ = out.insert(EdgeException {
            from: parse_module(from_raw, &format!("{entry_ctx}.from"))?,
            to: parse_module(to_raw, &format!("{entry_ctx}.to"))?,
        });
    }
    Ok(out)
}

fn parse_stand_ins(root: &toml::Table) -> Result<BTreeMap<String, StandIn>, PolicyError> {
    let mut stand_ins = BTreeMap::new();
    let Some(val) = root.get("stand_ins") else {
        return Ok(stand_ins);
    };
    let tbl = val
        .as_table()
        .ok_or_else(|| err("stand_ins: expected table"))?;
    for (pkg, entry) in tbl {
        let pkg_name = validate_policy_name(pkg, "stand_ins")?;
        let ctx = format!("stand_ins.{pkg_name}");
        let sub = entry
            .as_table()
            .ok_or_else(|| err(format!("{ctx}: expected table")))?;
        reject_unknown_keys(sub, &["sha256", "lakefile"], &[], &ctx)?;
        let sha256 = sub
            .get("sha256")
            .and_then(toml::Value::as_str)
            .ok_or_else(|| err(format!("{ctx}.sha256: required string")))?;
        let lake_table = sub
            .get("lakefile")
            .and_then(toml::Value::as_table)
            .ok_or_else(|| err(format!("{ctx}.lakefile: required table")))?;
        let stand_in =
            StandIn::new(sha256, lake_table).map_err(|e: LakeError| err(format!("{ctx}: {e}")))?;
        let _ = stand_ins.insert(pkg_name, stand_in);
    }
    Ok(stand_ins)
}

fn parse_classes(root: &toml::Table) -> Result<(Vec<ClassRule>, BTreeSet<String>), PolicyError> {
    let mut classes = Vec::new();
    let mut class_names = BTreeSet::new();
    let _ = class_names.insert("other".to_owned());
    let Some(val) = root.get("class") else {
        return Ok((classes, class_names));
    };
    let arr = val
        .as_array()
        .ok_or_else(|| err("class: expected array of tables"))?;
    for (idx, item) in arr.iter().enumerate() {
        let ctx = format!("class[{idx}]");
        let sub = item
            .as_table()
            .ok_or_else(|| err(format!("{ctx}: expected table")))?;
        let name = req_name(sub, "name", &ctx)?;
        if !class_names.insert(name.clone()) {
            return Err(err(format!("{ctx}: duplicate class `{name}`")));
        }
        classes.push(ClassRule {
            name,
            selector: parse_selector(sub, &ctx, &["name"])?,
        });
    }
    Ok((classes, class_names))
}

fn parse_lanes(
    root: &toml::Table,
    class_names: &BTreeSet<String>,
) -> Result<Vec<LaneRule>, PolicyError> {
    let mut lanes = Vec::new();
    let Some(val) = root.get("lane") else {
        return Ok(lanes);
    };
    let arr = val
        .as_array()
        .ok_or_else(|| err("lane: expected array of tables"))?;
    for (idx, item) in arr.iter().enumerate() {
        let ctx = format!("lane[{idx}]");
        let sub = item
            .as_table()
            .ok_or_else(|| err(format!("{ctx}: expected table")))?;
        let name = req_name(sub, "name", &ctx)?;
        let allows: BTreeSet<String> = parse_name_vec(sub, "allows", &ctx)?.into_iter().collect();
        for cls in &allows {
            if !class_names.contains(cls) {
                return Err(err(format!("{ctx}.allows: unknown class `{cls}`")));
            }
        }
        lanes.push(LaneRule {
            name,
            selector: parse_selector(sub, &ctx, &["name", "allows", "exceptions"])?,
            allows,
            exceptions: parse_exceptions(sub, "exceptions", &ctx)?,
        });
    }
    Ok(lanes)
}

fn parse_no_edges(root: &toml::Table) -> Result<Vec<NoEdgeRule>, PolicyError> {
    let mut rules = Vec::new();
    let Some(val) = root.get("no_edge") else {
        return Ok(rules);
    };
    let arr = val
        .as_array()
        .ok_or_else(|| err("no_edge: expected array of tables"))?;
    for (idx, item) in arr.iter().enumerate() {
        let ctx = format!("no_edge[{idx}]");
        let sub = item
            .as_table()
            .ok_or_else(|| err(format!("{ctx}: expected table")))?;
        reject_unknown_keys(
            sub,
            &[
                "name",
                "from",
                "to",
                "except_from",
                "allow_anchors",
                "exceptions",
            ],
            &[],
            &ctx,
        )?;
        let name = req_name(sub, "name", &ctx)?;
        let from_tbl = sub
            .get("from")
            .and_then(toml::Value::as_table)
            .ok_or_else(|| err(format!("{ctx}.from: required table")))?;
        let to_tbl = sub
            .get("to")
            .and_then(toml::Value::as_table)
            .ok_or_else(|| err(format!("{ctx}.to: required table")))?;
        let except_from = match sub.get("except_from") {
            None => None,
            Some(v) => {
                let t = v
                    .as_table()
                    .ok_or_else(|| err(format!("{ctx}.except_from: expected table")))?;
                Some(parse_selector(t, &format!("{ctx}.except_from"), &[])?)
            }
        };
        rules.push(NoEdgeRule {
            name,
            from: parse_selector(from_tbl, &format!("{ctx}.from"), &[])?,
            to: parse_selector(to_tbl, &format!("{ctx}.to"), &[])?,
            except_from,
            allow_anchors: opt_bool(sub, "allow_anchors", &ctx, false)?,
            exceptions: parse_exceptions(sub, "exceptions", &ctx)?,
        });
    }
    Ok(rules)
}

fn parse_no_paths(root: &toml::Table) -> Result<Vec<NoPathRule>, PolicyError> {
    let mut rules = Vec::new();
    let Some(val) = root.get("no_path") else {
        return Ok(rules);
    };
    let arr = val
        .as_array()
        .ok_or_else(|| err("no_path: expected array of tables"))?;
    for (idx, item) in arr.iter().enumerate() {
        let ctx = format!("no_path[{idx}]");
        let sub = item
            .as_table()
            .ok_or_else(|| err(format!("{ctx}: expected table")))?;
        reject_unknown_keys(
            sub,
            &["name", "from_anchors", "from", "to", "stop_at"],
            &[],
            &ctx,
        )?;
        let name = req_name(sub, "name", &ctx)?;
        let from_anchors = opt_bool(sub, "from_anchors", &ctx, false)?;
        let from = match sub.get("from") {
            None => None,
            Some(v) => {
                let t = v
                    .as_table()
                    .ok_or_else(|| err(format!("{ctx}.from: expected table")))?;
                Some(parse_selector(t, &format!("{ctx}.from"), &[])?)
            }
        };
        if !from_anchors && from.is_none() {
            return Err(err(format!("{ctx}: set from_anchors = true or [from]")));
        }
        let to_tbl = sub
            .get("to")
            .and_then(toml::Value::as_table)
            .ok_or_else(|| err(format!("{ctx}.to: required table")))?;
        let stop_at = match sub.get("stop_at") {
            None => None,
            Some(v) => {
                let t = v
                    .as_table()
                    .ok_or_else(|| err(format!("{ctx}.stop_at: expected table")))?;
                Some(parse_selector(t, &format!("{ctx}.stop_at"), &[])?)
            }
        };
        rules.push(NoPathRule {
            name,
            from_anchors,
            from,
            to: parse_selector(to_tbl, &format!("{ctx}.to"), &[])?,
            stop_at,
        });
    }
    Ok(rules)
}

fn parse_trust(root: &toml::Table) -> Result<TrustPolicy, PolicyError> {
    let Some(val) = root.get("trust") else {
        return Ok(TrustPolicy::default());
    };
    let table = val.as_table().ok_or_else(|| err("trust: expected table"))?;
    reject_unknown_keys(
        table,
        &[
            "forbid_sorry",
            "forbid_axiom",
            "forbid_opaque",
            "forbid_unsafe",
            "forbid_native_decide",
            "forbid_runtime_override",
            "forbid_skip_kernel",
            "forbid_metaprogram",
            "allow",
        ],
        &[],
        "trust",
    )?;
    let mut allow = Vec::new();
    if let Some(entries) = table.get("allow") {
        let arr = entries
            .as_array()
            .ok_or_else(|| err("trust.allow: expected array of tables"))?;
        for (i, item) in arr.iter().enumerate() {
            let ctx = format!("trust.allow[{i}]");
            let sub = item
                .as_table()
                .ok_or_else(|| err(format!("{ctx}: expected table")))?;
            let raw_kind = req_name(sub, "kind", &ctx)?;
            let kind =
                TrustKind::from_str(&raw_kind).map_err(|e| err(format!("{ctx}.kind: {e}")))?;
            let selector = parse_selector(sub, &ctx, &["kind"])?;
            let has_constraint = selector.origin.is_some()
                || !selector.prefixes.is_empty()
                || !selector.modules.is_empty()
                || selector.suffix.is_some()
                || selector.generated.is_some();
            if !has_constraint {
                return Err(err(format!(
                    "{ctx}: requires at least one selector constraint (`origin`, `prefixes`, \
                     `modules`, `suffix`, or `generated`)"
                )));
            }
            allow.push(TrustAllowRule { kind, selector });
        }
    }
    let mut forbidden = BTreeSet::new();
    for (key, kind) in [
        ("forbid_sorry", TrustKind::Sorry),
        ("forbid_axiom", TrustKind::Axiom),
        ("forbid_opaque", TrustKind::Opaque),
        ("forbid_unsafe", TrustKind::Unsafe),
        ("forbid_native_decide", TrustKind::NativeDecide),
        ("forbid_runtime_override", TrustKind::RuntimeOverride),
        ("forbid_skip_kernel", TrustKind::SkipKernel),
        ("forbid_metaprogram", TrustKind::Metaprogram),
    ] {
        if opt_bool(table, key, "trust", false)? {
            let _ = forbidden.insert(kind);
        }
    }
    Ok(TrustPolicy { forbidden, allow })
}

struct ViolationSink {
    kept: Vec<Violation>,
    total: usize,
    limit: usize,
}

impl ViolationSink {
    const fn new(limit: usize) -> Self {
        Self {
            kept: Vec::new(),
            total: 0,
            limit,
        }
    }

    const fn has_room(&self) -> bool {
        self.kept.len() < self.limit
    }

    fn record(&mut self, build: impl FnOnce() -> Violation) {
        self.total = self.total.saturating_add(1);
        if self.has_room() {
            self.kept.push(build());
        }
    }
}

impl Policy {
    /// Parses a boundary policy TOML document strictly, rejecting unknown keys,
    /// invalid types, and oversized rule identifiers.
    ///
    /// # Errors
    ///
    /// [`PolicyError`] when the TOML is invalid or violates the policy schema.
    pub fn parse(source: &str) -> Result<Self, PolicyError> {
        let root: toml::Table =
            toml::from_str(source).map_err(|e| err(format!("policy TOML: {e}")))?;
        reject_unknown_keys(
            &root,
            &[
                "stand_ins",
                "class",
                "lane",
                "no_edge",
                "no_path",
                "forbid_dangling",
                "forbid_unread",
                "trust",
            ],
            &[],
            "policy",
        )?;
        let stand_ins = parse_stand_ins(&root)?;
        let (classes, class_names) = parse_classes(&root)?;
        let lanes = parse_lanes(&root, &class_names)?;
        let no_edges = parse_no_edges(&root)?;
        let no_paths = parse_no_paths(&root)?;
        let forbid_dangling = opt_bool(&root, "forbid_dangling", "policy", true)?;
        let forbid_unread = opt_bool(&root, "forbid_unread", "policy", true)?;
        let trust = parse_trust(&root)?;
        Ok(Self {
            stand_ins,
            classes,
            lanes,
            no_edges,
            no_paths,
            forbid_dangling,
            forbid_unread,
            trust,
        })
    }

    /// Whether any `no_edge` (`allow_anchors`) or `no_path` (`from_anchors`)
    /// rule in this policy depends on graph entry-point anchors.
    #[must_use]
    pub fn uses_anchors(&self) -> bool {
        self.no_edges.iter().any(|rule| rule.allow_anchors)
            || self.no_paths.iter().any(|rule| rule.from_anchors)
    }

    fn classify_nodes<'a>(&'a self, graph: &Graph) -> Vec<&'a str> {
        graph
            .ids()
            .map(|id| {
                graph.node(id).map_or("other", |node| {
                    self.classes
                        .iter()
                        .find(|cls| cls.selector.matches(node))
                        .map_or("other", |cls| cls.name.as_str())
                })
            })
            .collect()
    }

    fn check_lanes(
        &self,
        graph: &Graph,
        node_classes: &[&str],
        sink: &mut ViolationSink,
    ) -> (usize, usize) {
        let mut edge_count = 0_usize;
        let mut lane_checked = 0_usize;
        for id in graph.ids() {
            let Some(node) = graph.node(id) else {
                continue;
            };
            let Node::Module {
                name: from_name,
                origin: Origin::Workspace,
                ..
            } = node
            else {
                continue;
            };
            let imports = graph.imports(id);
            edge_count += imports.len();

            if let Some(lane) = self.lanes.iter().find(|lane| lane.selector.matches(node)) {
                lane_checked += 1;
                for &target in imports {
                    let target_class = node_classes.get(target.index()).copied().unwrap_or("other");
                    if lane.allows.contains(target_class) {
                        continue;
                    }
                    let Some(Node::Module { name: to_name, .. }) = graph.node(target) else {
                        continue;
                    };
                    if lane.exceptions.contains(&EdgeException {
                        from: from_name.clone(),
                        to: to_name.clone(),
                    }) {
                        continue;
                    }
                    sink.record(|| Violation::Lane {
                        lane: lane.name.clone(),
                        from: from_name.as_str().to_owned(),
                        to: to_name.as_str().to_owned(),
                        target_class: target_class.to_owned(),
                    });
                }
            }
        }
        (edge_count, lane_checked)
    }

    fn check_no_edges(
        &self,
        graph: &Graph,
        sink: &mut ViolationSink,
        opaque_unread: &mut BTreeSet<NodeId>,
    ) {
        let anchors = graph.anchors();
        let track_opaque = graph.has_opaque_packages() && self.forbid_unread;
        for rule in &self.no_edges {
            let from_set = rule.from.select(graph);
            let to_set = rule.to.select(graph);
            let exempt_set = rule.except_from.as_ref().map(|sel| sel.select(graph));
            for from in from_set.iter() {
                if exempt_set.as_ref().is_some_and(|ex| ex.contains(from)) {
                    continue;
                }
                let Some(Node::Module {
                    name: from_name,
                    origin: from_origin,
                    ..
                }) = graph.node(from)
                else {
                    continue;
                };
                if rule.allow_anchors && anchors.contains(from_name) {
                    continue;
                }
                if track_opaque && matches!(from_origin, Origin::Package(_)) {
                    let _ = opaque_unread.insert(from);
                    continue;
                }
                for &to in graph.imports(from) {
                    if !to_set.contains(to) {
                        continue;
                    }
                    let Some(Node::Module { name: to_name, .. }) = graph.node(to) else {
                        continue;
                    };
                    if rule.exceptions.contains(&EdgeException {
                        from: from_name.clone(),
                        to: to_name.clone(),
                    }) {
                        continue;
                    }
                    sink.record(|| Violation::NoEdge {
                        rule: rule.name.clone(),
                        from: from_name.as_str().to_owned(),
                        to: to_name.as_str().to_owned(),
                    });
                }
            }
        }
    }

    fn check_no_paths(
        &self,
        graph: &Graph,
        sink: &mut ViolationSink,
        opaque_unread: &mut BTreeSet<NodeId>,
    ) {
        let anchors = graph.anchors();
        let track_opaque = graph.has_opaque_packages() && self.forbid_unread;
        for rule in &self.no_paths {
            let mut roots = Vec::new();
            if rule.from_anchors {
                for anchor in anchors {
                    if let Some(id) = graph.module(anchor) {
                        roots.push(id);
                    }
                }
            }
            if let Some(sel) = &rule.from {
                roots.extend(sel.select(graph).iter());
            }
            let forbidden = rule.to.select(graph);
            let stops = rule.stop_at.as_ref().map(|sel| sel.select(graph));
            let reach = graph.reach(&roots, |id| stops.as_ref().is_none_or(|s| !s.contains(id)));
            for target in forbidden.iter() {
                if !reach.contains(target) {
                    continue;
                }
                sink.record(|| {
                    let path = reach
                        .path(target)
                        .unwrap_or_default()
                        .into_iter()
                        .filter_map(|id| graph.label(id))
                        .collect();
                    Violation::NoPath {
                        rule: rule.name.clone(),
                        path,
                    }
                });
            }
            if track_opaque {
                for reached in reach.nodes() {
                    if forbidden.contains(reached)
                        || stops.as_ref().is_some_and(|s| s.contains(reached))
                    {
                        continue;
                    }
                    if matches!(
                        graph.node(reached),
                        Some(Node::Module {
                            origin: Origin::Package(_),
                            ..
                        })
                    ) {
                        let _ = opaque_unread.insert(reached);
                    }
                }
            }
        }
    }

    /// Evaluates every rule in this policy against `graph`, retaining all
    /// violation witnesses.
    ///
    /// When `[trust]` rules are active, callers must provide workspace module
    /// sources via [`Policy::check_sources_bounded`] or
    /// [`Policy::check_module_set_bounded`]; calling this graph-only method
    /// fails closed on every unscanned workspace module.
    #[must_use]
    pub fn check(&self, graph: &Graph) -> Report {
        self.check_bounded(graph, usize::MAX)
    }

    /// Evaluates every rule in this policy against `graph`, counting every
    /// violation in [`Report::total_violations`] while retaining at most
    /// `max_violations` witness records in [`Report::violations`].
    ///
    /// Fails closed on unscanned workspace modules if `[trust]` rules are active.
    #[must_use]
    pub fn check_bounded(&self, graph: &Graph, max_violations: usize) -> Report {
        self.check_sources_bounded(graph, std::iter::empty(), max_violations)
    }

    /// Evaluates both import-boundary rules over `graph` and any active
    /// `[trust]` rules over every member in `set`.
    ///
    /// When `[trust]` rules are active, `set` and `graph` must agree on
    /// workspace membership and Aeneas provenance; any absent, external,
    /// duplicate, or provenance-mismatched module fails closed as
    /// [`Violation::TrustScanError`].
    #[must_use]
    pub fn check_module_set_bounded(
        &self,
        graph: &Graph,
        set: &ModuleSet,
        max_violations: usize,
    ) -> Report {
        self.check_sources_bounded(
            graph,
            set.members().iter().map(|member| {
                (
                    member.name(),
                    member.path(),
                    Ok(Cow::Borrowed(member.text())),
                )
            }),
            max_violations,
        )
    }

    /// Evaluates both import-boundary rules over `graph` and any active
    /// `[trust]` rules over caller-provided workspace module sources.
    ///
    /// When `[trust]` rules are active, `sources` must provide each
    /// `Origin::Workspace` module in `graph` exactly once with matching Aeneas
    /// provenance; missing, unknown, non-workspace, duplicate, unreadable, or
    /// provenance-mismatched sources fail closed as
    /// [`Violation::TrustScanError`].
    #[must_use]
    pub fn check_sources_bounded<'a, I>(
        &self,
        graph: &Graph,
        sources: I,
        max_violations: usize,
    ) -> Report
    where
        I: IntoIterator<Item = (&'a ModuleName, &'a str, Result<Cow<'a, str>, String>)>,
    {
        let mut sink = ViolationSink::new(max_violations);
        let mut opaque_unread = BTreeSet::new();
        let node_classes = self.classify_nodes(graph);
        let (workspace_edges, lane_checked) = self.check_lanes(graph, &node_classes, &mut sink);
        self.check_no_edges(graph, &mut sink, &mut opaque_unread);
        self.check_no_paths(graph, &mut sink, &mut opaque_unread);

        if self.forbid_dangling {
            for dangling in graph.dangling() {
                let Some(Node::Module {
                    name: from_name,
                    origin: Origin::Workspace,
                    ..
                }) = graph.node(dangling.from)
                else {
                    continue;
                };
                sink.record(|| Violation::Dangling {
                    from: from_name.as_str().to_owned(),
                    import: dangling.module.as_str().to_owned(),
                    detail: format!("{:?}", dangling.resolution),
                });
            }
        }

        if self.forbid_unread {
            for id in graph.ids() {
                if (graph.unread(id) || opaque_unread.contains(&id))
                    && let Some(label) = graph.label(id)
                {
                    sink.record(|| Violation::Unread { module: label });
                }
            }
        }

        let trust_checked = if self.trust.is_active() {
            self.check_trust_sources(graph, sources, max_violations, &mut sink)
        } else {
            0
        };

        Report {
            nodes: graph.len(),
            workspace_edges,
            lane_checked,
            trust_checked,
            total_violations: sink.total,
            violations: sink.kept,
        }
    }

    fn check_trust_sources<'a, I>(
        &self,
        graph: &Graph,
        sources: I,
        max_violations: usize,
        sink: &mut ViolationSink,
    ) -> usize
    where
        I: IntoIterator<Item = (&'a ModuleName, &'a str, Result<Cow<'a, str>, String>)>,
    {
        let mut supplied = NodeSet::new(graph.len());
        let mut trust_checked = 0_usize;
        for (name, path, text_result) in sources {
            let safe_path = quote(path, DETAIL);
            let Some(id) = graph.module(name) else {
                sink.record(|| Violation::TrustScanError {
                    module: name.as_str().to_owned(),
                    path: safe_path,
                    detail: "supplied module is absent from graph".to_owned(),
                });
                continue;
            };
            let Some(
                node @ Node::Module {
                    origin: Origin::Workspace,
                    provenance,
                    ..
                },
            ) = graph.node(id)
            else {
                sink.record(|| Violation::TrustScanError {
                    module: name.as_str().to_owned(),
                    path: safe_path,
                    detail: "supplied module is not a workspace module in graph".to_owned(),
                });
                continue;
            };
            if supplied.contains(id) {
                sink.record(|| Violation::TrustScanError {
                    module: name.as_str().to_owned(),
                    path: safe_path,
                    detail: "duplicate workspace module source in trust audit".to_owned(),
                });
                continue;
            }
            supplied.insert(id);
            match text_result {
                Err(detail) => {
                    sink.record(|| Violation::TrustScanError {
                        module: name.as_str().to_owned(),
                        path: safe_path,
                        detail: quote(&detail, DETAIL),
                    });
                }
                Ok(text) => {
                    if aeneas::provenance(&text).as_ref() != provenance.as_deref() {
                        sink.record(|| Violation::TrustScanError {
                            module: name.as_str().to_owned(),
                            path: safe_path,
                            detail: "module provenance does not match graph".to_owned(),
                        });
                        continue;
                    }
                    let mask = self.trust.effective_mask(node);
                    let room = max_violations.saturating_sub(sink.kept.len());
                    match trust::scan_filtered_bounded(&text, room, |kind| mask & kind.bit() != 0) {
                        Ok(scan_report) => {
                            trust_checked += 1;
                            sink.total = sink.total.saturating_add(scan_report.total_findings);
                            for finding in scan_report.findings {
                                sink.kept.push(Violation::Trust {
                                    module: name.as_str().to_owned(),
                                    path: safe_path.clone(),
                                    kind: finding.kind,
                                    spelling: finding.spelling,
                                    line: finding.line,
                                    column: finding.column,
                                });
                            }
                        }
                        Err(err) => {
                            sink.record(|| Violation::TrustScanError {
                                module: name.as_str().to_owned(),
                                path: safe_path,
                                detail: err.to_string(),
                            });
                        }
                    }
                }
            }
        }
        // Fail closed if any workspace module in the graph lacked source text.
        for id in graph.ids() {
            if let Some(Node::Module {
                name,
                origin: Origin::Workspace,
                ..
            }) = graph.node(id)
                && !supplied.contains(id)
            {
                sink.record(|| Violation::TrustScanError {
                    module: name.as_str().to_owned(),
                    path: "<unprovided>".to_owned(),
                    detail: "workspace module source missing from trust audit".to_owned(),
                });
            }
        }
        trust_checked
    }
}

/// One boundary policy violation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Violation {
    /// A source in `lane` directly imported a target in a disallowed class.
    Lane {
        /// Lane name.
        lane: String,
        /// Importing module.
        from: String,
        /// Imported module.
        to: String,
        /// Target's resolved class.
        target_class: String,
    },
    /// A forbidden direct edge matched a `no_edge` rule.
    NoEdge {
        /// Rule name.
        rule: String,
        /// Importing module.
        from: String,
        /// Imported module.
        to: String,
    },
    /// A forbidden path matched a `no_path` rule.
    NoPath {
        /// Rule name.
        rule: String,
        /// Shortest import chain from root to forbidden target.
        path: Vec<String>,
    },
    /// A workspace module declared an unresolved or ambiguous import.
    Dangling {
        /// Importing module.
        from: String,
        /// Unresolved import name.
        import: String,
        /// Resolution detail.
        detail: String,
    },
    /// A reached package module's header could not be read.
    Unread {
        /// Unread package module label.
        module: String,
    },
    /// A workspace module contained a forbidden proof-trust construct.
    Trust {
        /// Module name.
        module: String,
        /// Quoted source file path.
        path: String,
        /// Forbidden trust category.
        kind: TrustKind,
        /// Quoted source token spelling.
        spelling: String,
        /// 1-based line number.
        line: usize,
        /// 1-based column number.
        column: usize,
    },
    /// A workspace module could not be scanned under active `[trust]` rules.
    TrustScanError {
        /// Module name.
        module: String,
        /// Quoted source file path (or `<unprovided>`).
        path: String,
        /// Failure detail.
        detail: String,
    },
}

impl fmt::Display for Violation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Lane {
                lane,
                from,
                to,
                target_class,
            } => write!(
                f,
                "lane {lane}: {from} may not import {to} (class {target_class})"
            ),
            Self::NoEdge { rule, from, to } => {
                write!(f, "no_edge {rule}: {from} may not directly import {to}")
            }
            Self::NoPath { rule, path } => {
                write!(f, "no_path {rule}: forbidden chain {}", path.join(" -> "))
            }
            Self::Dangling {
                from,
                import,
                detail,
            } => write!(f, "dangling import from {from} to {import}: {detail}"),
            Self::Unread { module } => write!(f, "unread package module {module}"),
            Self::Trust {
                module,
                path,
                kind,
                spelling,
                line,
                column,
            } => write!(
                f,
                "trust {kind} in {module} ({path}:{line}:{column}): `{spelling}`"
            ),
            Self::TrustScanError {
                module,
                path,
                detail,
            } => write!(f, "trust scan error in {module} ({path}): {detail}"),
        }
    }
}

/// Summary and violations of checking one [`Graph`] against one [`Policy`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    /// Total nodes in the import graph.
    pub nodes: usize,
    /// Direct imports inspected across workspace modules.
    pub workspace_edges: usize,
    /// Workspace modules matched by a lane.
    pub lane_checked: usize,
    /// Workspace modules scanned under active `[trust]` rules.
    pub trust_checked: usize,
    /// Total violations found across all rules (may exceed `violations.len()`
    /// when evaluated via [`Policy::check_bounded`]).
    pub total_violations: usize,
    /// Retained violation witnesses (empty when `total_violations == 0` or
    /// `max_violations == 0`).
    pub violations: Vec<Violation>,
}

impl Report {
    /// Whether zero violations were found.
    #[must_use]
    pub const fn is_ok(&self) -> bool {
        self.total_violations == 0
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;
    use crate::lean::{
        graph::Graph,
        tests::{Entry, Tree},
        workspace::Workspace,
    };

    fn minimal_toolchain() -> Tree {
        let mut tree = Tree::default();
        tree.insert("Init.lean", Entry::File(b"prelude\n".to_vec()));
        tree.insert("Lean.lean", Entry::File(b"import Init\n".to_vec()));
        tree.insert("lake/Lake.lean", Entry::File(b"import Init\n".to_vec()));
        tree
    }

    fn load_graph(files: &Tree) -> Graph {
        let tc = minimal_toolchain();
        let ws = Workspace::load(files, |_| Ok(Tree::default()), &tc, &BTreeMap::new())
            .expect("workspace loads");
        Graph::of(&ws).expect("graph builds")
    }

    #[test]
    fn lanes_no_edge_and_no_path_enforce_monotone_boundaries() {
        let mut files = Tree::default();
        files.insert(
            "lakefile.toml",
            Entry::File(
                br#"
name = "Demo"
[[lean_lib]]
name = "Lupum"
srcDir = "Lupum"
globs = ["Lupum", "Lupum.*"]
[[lean_lib]]
name = "Minerva"
srcDir = "Minerva"
globs = ["Minerva", "Minerva.*"]
"#
                .to_vec(),
            ),
        );
        files.insert(
            "lake-manifest.json",
            Entry::File(
                br#"{"version":"1.1.0","packagesDir":".lake/packages","packages":[]}"#.to_vec(),
            ),
        );
        files.insert(".lake", Entry::Directory);
        files.insert("Lupum/Lupum.lean", Entry::File(b"import Init\n".to_vec()));
        files.insert(
            "Minerva/Minerva.lean",
            Entry::File(b"import Lupum\nimport Minerva.Helper\n".to_vec()),
        );
        files.insert(
            "Minerva/Minerva/Helper.lean",
            Entry::File(b"import Minerva.OptLeaf\n".to_vec()),
        );
        files.insert(
            "Minerva/Minerva/OptLeaf.lean",
            Entry::File(b"import Init\n".to_vec()),
        );

        let graph = load_graph(&files);
        let policy = Policy::parse(
            r#"
[[class]]
name = "core"
origin = "core"

[[class]]
name = "lupum"
origin = "workspace"
prefixes = ["Lupum"]

[[class]]
name = "semantic"
origin = "workspace"
prefixes = ["Minerva"]

[[lane]]
name = "lupum"
origin = "workspace"
prefixes = ["Lupum"]
allows = ["core", "lupum"]

[[lane]]
name = "semantic"
origin = "workspace"
prefixes = ["Minerva"]
allows = ["core", "lupum", "semantic"]

[[no_path]]
name = "public-roots-opt-in"
from_anchors = true
[no_path.to]
modules = ["Minerva.OptLeaf"]
"#,
        )
        .expect("policy parses");

        let report = policy.check(&graph);
        assert!(!report.is_ok());
        assert!(matches!(
            report.violations.as_slice(),
            [Violation::NoPath { rule, path }]
                if rule == "public-roots-opt-in" && path.len() == 3
        ));

        // Removing the edge from Helper to OptLeaf restores compliance (antitonicity).
        files.insert(
            "Minerva/Minerva/Helper.lean",
            Entry::File(b"import Lupum\n".to_vec()),
        );
        let clean = policy.check(&load_graph(&files));
        assert!(
            clean.is_ok(),
            "unexpected violations: {:?}",
            clean.violations
        );

        // Adding a forbidden Lupum -> Minerva edge trips the lupum lane.
        files.insert(
            "Lupum/Lupum.lean",
            Entry::File(b"import Minerva.Helper\n".to_vec()),
        );
        let bad_lane = policy.check(&load_graph(&files));
        assert!(matches!(
            bad_lane.violations.as_slice(),
            [Violation::Lane { lane, from, to, target_class }]
                if lane == "lupum"
                    && from == "Lupum"
                    && to == "Minerva.Helper"
                    && target_class == "semantic"
        ));
    }

    #[test]
    fn unknown_class_in_lane_is_refused() {
        let err = Policy::parse(
            r#"
[[lane]]
name = "lupum"
prefixes = ["Lupum"]
allows = ["nonexistent"]
"#,
        )
        .unwrap_err();
        assert!(err.to_string().contains("unknown class"));
    }

    #[test]
    fn module_set_graph_classifies_origins_provenance_anchors_and_deferred() {
        use crate::lean::{aeneas::MARKER, roots::SourceRoots};

        let mut tree = Tree::default();
        tree.insert(
            "Core/Base.lean",
            Entry::File(b"import Init.Core\n".to_vec()),
        );
        tree.insert(
            "Core/App.lean",
            Entry::File(
                b"import Core.Base\nimport Batteries.List\nimport Pending.Deferred\n".to_vec(),
            ),
        );
        tree.insert(
            "Gen/Kernel.lean",
            Entry::File(format!("{MARKER}\n-- [merci]\nimport Aeneas\n").into_bytes()),
        );
        // Add Pending.Root so `Pending` is an owned component and `Pending.Deferred` can be deferred.
        tree.insert("Pending/Root.lean", Entry::File(Vec::new()));
        let index = SourceRoots::index(&[("lean", &tree)]).unwrap();
        let entries = [
            ModuleName::new("Core.App").unwrap(),
            ModuleName::new("Gen.Kernel").unwrap(),
            ModuleName::new("Pending.Root").unwrap(),
        ];
        let pending = BTreeSet::from([ModuleName::new("Pending.Deferred").unwrap()]);
        let set = index.close(&entries, &pending).unwrap();
        let anchors = BTreeSet::from([ModuleName::new("Core.App").unwrap()]);
        let graph = Graph::of_module_set(&set, &anchors).unwrap();

        assert!(graph.has_opaque_packages());
        assert_eq!(
            graph.packages(),
            &BTreeSet::from(["Aeneas".to_owned(), "Batteries".to_owned()])
        );
        assert_eq!(graph.anchors(), &anchors);

        let init_id = graph
            .module(&ModuleName::new("Init.Core").unwrap())
            .unwrap();
        assert!(matches!(
            graph.node(init_id),
            Some(Node::Module {
                origin: Origin::Core,
                provenance: None,
                ..
            })
        ));
        let bat_id = graph
            .module(&ModuleName::new("Batteries.List").unwrap())
            .unwrap();
        assert!(matches!(
            graph.node(bat_id),
            Some(Node::Module {
                origin: Origin::Package(pkg),
                provenance: None,
                ..
            }) if pkg == "Batteries"
        ));
        let gen_id = graph
            .module(&ModuleName::new("Gen.Kernel").unwrap())
            .unwrap();
        assert!(matches!(
            graph.node(gen_id),
            Some(Node::Module {
                origin: Origin::Workspace,
                provenance: Some(_),
                ..
            })
        ));

        // Deferred import surfaces as a Dangling violation under default forbid_dangling = true.
        let policy = Policy::parse("").unwrap();
        let report = policy.check(&graph);
        assert!(matches!(
            report.violations.as_slice(),
            [Violation::Dangling { from, import, .. }]
                if from == "Core.App" && import == "Pending.Deferred"
        ));
    }

    #[test]
    fn module_set_policy_fails_closed_on_opaque_package_edges_and_paths() {
        use crate::lean::{aeneas::MARKER, roots::SourceRoots};

        let mut tree = Tree::default();
        tree.insert(
            "Core.lean",
            Entry::File(b"import Batteries.List\n".to_vec()),
        );
        tree.insert(
            "Gen.lean",
            Entry::File(format!("{MARKER}\n-- [merci]\nimport Aeneas\n").into_bytes()),
        );
        let index = SourceRoots::index(&[("lean", &tree)]).unwrap();
        let entries = [
            ModuleName::new("Core").unwrap(),
            ModuleName::new("Gen").unwrap(),
        ];
        let set = index.close(&entries, &BTreeSet::new()).unwrap();
        let graph = Graph::of_module_set(&set, &BTreeSet::new()).unwrap();

        // Unguarded `no_path` targeting an external package fails closed on reached opaque package.
        let unguarded = Policy::parse(
            r#"
[[no_path]]
name = "core-no-aeneas"
[no_path.from]
modules = ["Core"]
[no_path.to]
origin = "package"
packages = ["Aeneas"]
"#,
        )
        .unwrap();
        let report = unguarded.check(&graph);
        assert!(matches!(
            report.violations.as_slice(),
            [Violation::Unread { module }] if module == "Batteries.List"
        ));

        // Stopping explicitly at Batteries passes cleanly.
        let guarded = Policy::parse(
            r#"
[[no_path]]
name = "core-no-aeneas"
[no_path.from]
modules = ["Core"]
[no_path.to]
origin = "package"
packages = ["Aeneas"]
[no_path.stop_at]
origin = "package"
packages = ["Batteries"]
"#,
        )
        .unwrap();
        assert!(guarded.check(&graph).is_ok());

        // Workspace-only `no_path` target ALSO fails closed on reached opaque packages
        // unless `stop_at` explicitly guards that package boundary.
        let ws_only = Policy::parse(
            r#"
[[no_path]]
name = "core-no-gen"
[no_path.from]
modules = ["Core"]
[no_path.to]
origin = "workspace"
generated = true
"#,
        )
        .unwrap();
        let report = ws_only.check(&graph);
        assert!(matches!(
            report.violations.as_slice(),
            [Violation::Unread { module }] if module == "Batteries.List"
        ));

        let ws_only_guarded = Policy::parse(
            r#"
[[no_path]]
name = "core-no-gen"
[no_path.from]
modules = ["Core"]
[no_path.to]
origin = "workspace"
generated = true
[no_path.stop_at]
origin = "package"
packages = ["Batteries"]
"#,
        )
        .unwrap();
        assert!(ws_only_guarded.check(&graph).is_ok());
    }

    #[test]
    fn module_set_no_edge_fails_closed_on_opaque_package_sources() {
        use crate::lean::roots::SourceRoots;

        let mut tree = Tree::default();
        tree.insert(
            "Core.lean",
            Entry::File(b"import Batteries.List\n".to_vec()),
        );
        let index = SourceRoots::index(&[("lean", &tree)]).unwrap();
        let set = index
            .close(&[ModuleName::new("Core").unwrap()], &BTreeSet::new())
            .unwrap();
        let graph = Graph::of_module_set(&set, &BTreeSet::new()).unwrap();

        // `no_edge` from an opaque package fails closed regardless of target origin.
        for target_origin in ["package", "workspace"] {
            let pkg_from = Policy::parse(&format!(
                r#"
[[no_edge]]
name = "pkg-no-target"
[no_edge.from]
origin = "package"
packages = ["Batteries"]
[no_edge.to]
origin = "{target_origin}"
"#
            ))
            .unwrap();
            let report = pkg_from.check(&graph);
            assert!(matches!(
                report.violations.as_slice(),
                [Violation::Unread { module }] if module == "Batteries.List"
            ));
        }

        // Direct workspace-to-package `no_edge` is exact and passes without spurious Unread.
        let ws_from = Policy::parse(
            r#"
[[no_edge]]
name = "core-no-aeneas-edge"
[no_edge.from]
origin = "workspace"
modules = ["Core"]
[no_edge.to]
origin = "package"
packages = ["Aeneas"]
"#,
        )
        .unwrap();
        assert!(ws_from.check(&graph).is_ok());
    }

    #[test]
    fn case_folded_toolchain_spelling_is_not_classified_as_core() {
        use crate::lean::roots::SourceRoots;

        let mut folded_tree = Tree::default();
        folded_tree.insert("A.lean", Entry::File(b"import lean.Custom\n".to_vec()));
        let folded_idx = SourceRoots::index(&[("lean", &folded_tree)]).unwrap();
        let folded_set = folded_idx
            .close(&[ModuleName::new("A").unwrap()], &BTreeSet::new())
            .unwrap();
        let folded_graph = Graph::of_module_set(&folded_set, &BTreeSet::new()).unwrap();
        let custom_id = folded_graph
            .module(&ModuleName::new("lean.Custom").unwrap())
            .unwrap();
        assert!(matches!(
            folded_graph.node(custom_id),
            Some(Node::Module {
                origin: Origin::Package(pkg),
                ..
            }) if pkg == "lean"
        ));
    }

    #[test]
    fn strict_policy_parser_refuses_unknown_keys_bad_types_and_oversized_names() {
        let long_name = "a".repeat(MAX_POLICY_NAME + 1);
        for (label, bad, needle) in [
            (
                "misspelled top-level rule",
                "[[no_paths]]\nname = \"x\"\n",
                "unknown key",
            ),
            (
                "unknown selector key in class",
                "[[class]]\nname = \"c\"\nprefix = [\"A\"]\n",
                "unknown key",
            ),
            (
                "non-bool forbid_dangling",
                "forbid_dangling = \"false\"\n",
                "expected bool",
            ),
            (
                "non-bool from_anchors",
                "[[no_path]]\nname = \"r\"\nfrom_anchors = \"yes\"\n[no_path.to]\nmodules = [\"A\"]\n",
                "expected bool",
            ),
            (
                "packages with workspace origin",
                "[[class]]\nname = \"c\"\norigin = \"workspace\"\npackages = [\"Foo\"]\n",
                "requires origin = \"package\"",
            ),
            (
                "oversized lane name",
                &format!("[[lane]]\nname = \"{long_name}\"\nallows = []\n"),
                "up to 256 bytes",
            ),
        ] {
            let err = Policy::parse(bad).unwrap_err();
            assert!(err.to_string().contains(needle), "{label}: {err}");
        }
    }

    #[test]
    fn check_bounded_caps_witnesses_while_counting_all_violations() {
        use crate::lean::roots::SourceRoots;

        let mut tree = Tree::default();
        let mut hub = String::new();
        for i in 0..100 {
            let name = format!("Leaf{i}");
            tree.insert(&format!("{name}.lean"), Entry::File(Vec::new()));
            hub.push_str("import ");
            hub.push_str(&name);
            hub.push('\n');
        }
        tree.insert("Hub.lean", Entry::File(hub.into_bytes()));
        let index = SourceRoots::index(&[("lean", &tree)]).unwrap();
        let set = index
            .close(&[ModuleName::new("Hub").unwrap()], &BTreeSet::new())
            .unwrap();
        let graph = Graph::of_module_set(&set, &BTreeSet::new()).unwrap();

        let policy = Policy::parse(
            r#"
[[lane]]
name = "hub"
origin = "workspace"
modules = ["Hub"]
allows = []
"#,
        )
        .unwrap();
        let bounded = policy.check_bounded(&graph, 10);
        assert!(!bounded.is_ok());
        assert_eq!(bounded.total_violations, 100);
        assert_eq!(bounded.violations.len(), 10);

        let zero = policy.check_bounded(&graph, 0);
        assert!(!zero.is_ok());
        assert_eq!(zero.total_violations, 100);
        assert_eq!(zero.violations.len(), 0);
    }

    proptest::proptest! {
        #[test]
        fn module_set_policy_is_antitone_and_order_independent(
            edges in proptest::collection::vec(proptest::bool::ANY, 15),
            keep in proptest::collection::vec(proptest::bool::ANY, 15),
            ext_bat in proptest::collection::vec(proptest::bool::ANY, 4),
            ext_aeneas in proptest::collection::vec(proptest::bool::ANY, 4),
            gen_flags in proptest::collection::vec(proptest::bool::ANY, 4),
        ) {
            use crate::lean::{aeneas::MARKER, roots::SourceRoots};

            // 4 workspace modules (M0..M3) with DAG edges i -> j (i < j) plus external imports.
            let names = ["M0", "M1", "M2", "M3"];
            let build_tree = |drop_unkept: bool| {
                let mut tree = Tree::default();
                let mut edge_idx = 0;
                for i in 0..4 {
                    let mut src = String::new();
                    if gen_flags[i] {
                        src.push_str(MARKER);
                        src.push_str("\n-- [demo]\n");
                    }
                    for target in names.iter().skip(i + 1) {
                        let present = edges[edge_idx] && (!drop_unkept || keep[edge_idx]);
                        edge_idx += 1;
                        if present {
                            src.push_str("import ");
                            src.push_str(target);
                            src.push('\n');
                        }
                    }
                    let bat_present = ext_bat[i] && (!drop_unkept || keep[edge_idx]);
                    edge_idx += 1;
                    if bat_present {
                        src.push_str("import Batteries.X\n");
                    }
                    let aen_present = ext_aeneas[i] && (!drop_unkept || keep[edge_idx]);
                    edge_idx += 1;
                    if aen_present {
                        src.push_str("import Aeneas\n");
                    }
                    tree.insert(&format!("{}.lean", names[i]), Entry::File(src.into_bytes()));
                }
                tree
            };

            let policy = Policy::parse(r#"
[[class]]
name = "gen"
origin = "workspace"
generated = true
[[class]]
name = "bat"
origin = "package"
packages = ["Batteries"]
[[class]]
name = "ws"
origin = "workspace"
[[lane]]
name = "m0"
origin = "workspace"
modules = ["M0"]
allows = ["ws", "bat"]
[[no_path]]
name = "m0-no-gen"
[no_path.from]
modules = ["M0"]
[no_path.to]
origin = "workspace"
generated = true
[[no_path]]
name = "m0-no-aeneas"
[no_path.from]
modules = ["M0"]
[no_path.to]
origin = "package"
packages = ["Aeneas"]
"#).unwrap();

            let full_tree = build_tree(false);
            let sub_tree = build_tree(true);
            let forward: Vec<ModuleName> = names.iter().map(|n| ModuleName::new(n).unwrap()).collect();
            let mut reverse = forward.clone();
            reverse.reverse();

            let idx_full = SourceRoots::index(&[("lean", &full_tree)]).unwrap();
            let g_fwd = Graph::of_module_set(&idx_full.close(&forward, &BTreeSet::new()).unwrap(), &BTreeSet::new()).unwrap();
            let g_rev = Graph::of_module_set(&idx_full.close(&reverse, &BTreeSet::new()).unwrap(), &BTreeSet::new()).unwrap();
            let rep_fwd = policy.check(&g_fwd);
            let rep_rev = policy.check(&g_rev);
            proptest::prop_assert_eq!(&rep_fwd, &rep_rev);

            let idx_sub = SourceRoots::index(&[("lean", &sub_tree)]).unwrap();
            let g_sub = Graph::of_module_set(&idx_sub.close(&forward, &BTreeSet::new()).unwrap(), &BTreeSet::new()).unwrap();
            let rep_sub = policy.check(&g_sub);

            // Antitonicity: removing edges never breaks a compliant graph.
            if rep_fwd.is_ok() {
                proptest::prop_assert!(rep_sub.is_ok(), "sub violated: {:?}", rep_sub.violations);
            }
        }
    }

    #[test]
    fn trust_policy_parses_enforces_allows_and_fails_closed() {
        use crate::lean::roots::SourceRoots;

        let policy = Policy::parse(
            r#"
[trust]
forbid_sorry = true
forbid_axiom = true
forbid_unsafe = true
forbid_runtime_override = true
forbid_skip_kernel = true

[[trust.allow]]
kind = "axiom"
origin = "workspace"
generated = true
"#,
        )
        .unwrap();

        let gen_header = "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\n-- [merci]\n";
        let mut tree = Tree::default();
        tree.insert(
            "Kernel.lean",
            Entry::File(format!("{gen_header}axiom ext : Nat\n").into_bytes()),
        );
        tree.insert(
            "Proof.lean",
            Entry::File(b"theorem t : True := by sorry\n@[implemented_by x] def y := 0\n".to_vec()),
        );
        let idx = SourceRoots::index(&[("lean", &tree)]).unwrap();
        let all: Vec<ModuleName> = idx.modules().cloned().collect();
        let set = idx.close(&all, &BTreeSet::new()).unwrap();
        let graph = Graph::of_module_set(&set, &BTreeSet::new()).unwrap();

        // Graph-only check fails closed when [trust] is active.
        let unscanned = policy.check(&graph);
        assert_eq!(unscanned.trust_checked, 0);
        assert_eq!(unscanned.total_violations, 2);
        assert!(
            unscanned
                .violations
                .iter()
                .all(|v| matches!(v, Violation::TrustScanError { .. }))
        );

        // Module-set check exempts `axiom` on generated `Kernel` but flags `sorry` and
        // `implemented_by` on `Proof`.
        let report = policy.check_module_set_bounded(&graph, &set, 1);
        assert_eq!(report.trust_checked, 2);
        assert_eq!(report.total_violations, 2);
        assert_eq!(report.violations.len(), 1);
        assert!(matches!(
            &report.violations[0],
            Violation::Trust {
                module,
                kind: TrustKind::Sorry,
                ..
            } if module == "Proof"
        ));

        // Read errors and lexical scan errors report TrustScanError and do NOT
        // increment `trust_checked`.
        let m_kernel = ModuleName::new("Kernel").unwrap();
        let m_proof = ModuleName::new("Proof").unwrap();
        let failed_scan = policy.check_sources_bounded(
            &graph,
            [
                (&m_kernel, "Kernel.lean", Err("io read failed".to_owned())),
                (&m_proof, "Proof.lean", Ok(Cow::Borrowed("/- unclosed"))),
            ],
            16,
        );
        assert_eq!(failed_scan.trust_checked, 0);
        assert_eq!(failed_scan.total_violations, 2);
        assert!(
            failed_scan
                .violations
                .iter()
                .all(|v| matches!(v, Violation::TrustScanError { .. }))
        );

        // Invalid [trust] configs are refused strictly.
        for bad in [
            "[trust]\nunknown_flag = true\n",
            "[trust]\nforbid_sorry = \"yes\"\n",
            "[trust]\n[[trust.allow]]\nkind = \"bogus\"\nmodules = [\"A\"]\n",
            "[trust]\n[[trust.allow]]\nkind = \"axiom\"\n",
        ] {
            assert!(Policy::parse(bad).is_err(), "expected failure for:\n{bad}");
        }
    }

    #[test]
    fn trust_policy_rejects_mismatched_graph_and_stale_provenance() {
        use super::super::roots::SourceRoots;

        let policy = Policy::parse(
            r#"
forbid_unread = false

[trust]
forbid_axiom = true

[[trust.allow]]
kind = "axiom"
origin = "workspace"
generated = true
"#,
        )
        .unwrap();

        let mut tree_a = Tree::default();
        tree_a.insert("A.lean", Entry::File(b"import Ext\ndef ok := 1\n".to_vec()));
        let idx_a = SourceRoots::index(&[("lean", &tree_a)]).unwrap();
        let set_a = idx_a
            .close(&[ModuleName::new("A").unwrap()], &BTreeSet::new())
            .unwrap();
        let graph_a = Graph::of_module_set(&set_a, &BTreeSet::new()).unwrap();

        let mut tree_ab = Tree::default();
        tree_ab.insert("A.lean", Entry::File(b"def ok := 1\n".to_vec()));
        tree_ab.insert("B.lean", Entry::File(b"axiom bad : False\n".to_vec()));
        tree_ab.insert("Ext.lean", Entry::File(b"axiom ext_bad : False\n".to_vec()));
        let idx_ab = SourceRoots::index(&[("lean", &tree_ab)]).unwrap();
        let all_ab: Vec<ModuleName> = idx_ab.modules().cloned().collect();
        let set_ab = idx_ab.close(&all_ab, &BTreeSet::new()).unwrap();

        let mismatched = policy.check_module_set_bounded(&graph_a, &set_ab, 16);
        assert_eq!(mismatched.trust_checked, 1);
        assert_eq!(mismatched.total_violations, 2);
        assert!(mismatched.violations.iter().any(|v| matches!(
            v,
            Violation::TrustScanError { module, detail, .. }
                if module == "B" && detail.contains("absent from graph")
        )));
        assert!(mismatched.violations.iter().any(|v| matches!(
            v,
            Violation::TrustScanError { module, detail, .. }
                if module == "Ext" && detail.contains("not a workspace module")
        )));

        // Stale provenance in `graph` (marking `Kernel` generated while the
        // audited source lacks the Aeneas header) fails closed instead of
        // granting the generated-module exemption.
        let gen_header = "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\n-- [merci]\n";
        let mut tree_gen = Tree::default();
        tree_gen.insert(
            "Kernel.lean",
            Entry::File(format!("{gen_header}def ok := 1\n").into_bytes()),
        );
        let idx_gen = SourceRoots::index(&[("lean", &tree_gen)]).unwrap();
        let set_gen = idx_gen
            .close(&[ModuleName::new("Kernel").unwrap()], &BTreeSet::new())
            .unwrap();
        let graph_gen = Graph::of_module_set(&set_gen, &BTreeSet::new()).unwrap();

        let m_kernel = ModuleName::new("Kernel").unwrap();
        let stale_prov = policy.check_sources_bounded(
            &graph_gen,
            [(
                &m_kernel,
                "Kernel.lean",
                Ok(Cow::Borrowed("axiom sneak : False\n")),
            )],
            16,
        );
        assert_eq!(stale_prov.trust_checked, 0);
        assert_eq!(stale_prov.total_violations, 1);
        assert!(matches!(
            &stale_prov.violations[0],
            Violation::TrustScanError { module, detail, .. }
                if module == "Kernel" && detail.contains("provenance does not match")
        ));
    }
}
