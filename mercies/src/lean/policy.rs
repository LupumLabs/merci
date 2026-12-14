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
    collections::{BTreeMap, BTreeSet},
    fmt,
};

use super::{
    graph::{Graph, Node, NodeSet},
    lake::{LakeError, StandIn},
    name::ModuleName,
    workspace::Origin,
};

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

fn parse_module(raw: &str, context: &str) -> Result<ModuleName, PolicyError> {
    ModuleName::new(raw).map_err(|e| err(format!("{context}: invalid module {raw:?}: {e}")))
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

fn parse_selector(table: &toml::Table, ctx: &str) -> Result<Selector, PolicyError> {
    let origin = if let Some(val) = table.get("origin") {
        let s = val
            .as_str()
            .ok_or_else(|| err(format!("{ctx}.origin: expected string")))?;
        match s {
            "any" => Some(OriginMatch::Any),
            "workspace" => Some(OriginMatch::Workspace),
            "core" => Some(OriginMatch::Core),
            "package" => Some(OriginMatch::Package(opt_string_vec(
                table, "packages", ctx,
            )?)),
            other => return Err(err(format!("{ctx}.origin: unknown origin {other:?}"))),
        }
    } else if table.contains_key("packages") {
        Some(OriginMatch::Package(opt_string_vec(
            table, "packages", ctx,
        )?))
    } else {
        None
    };
    let suffix = match table.get("suffix") {
        None => None,
        Some(v) => Some(
            v.as_str()
                .ok_or_else(|| err(format!("{ctx}.suffix: expected string")))?
                .to_owned(),
        ),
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
        let sub = item
            .as_table()
            .ok_or_else(|| err(format!("{ctx}.{key}[{idx}]: expected table")))?;
        let from_raw = sub
            .get("from")
            .and_then(toml::Value::as_str)
            .ok_or_else(|| err(format!("{ctx}.{key}[{idx}].from: required string")))?;
        let to_raw = sub
            .get("to")
            .and_then(toml::Value::as_str)
            .ok_or_else(|| err(format!("{ctx}.{key}[{idx}].to: required string")))?;
        let _ = out.insert(EdgeException {
            from: parse_module(from_raw, &format!("{ctx}.{key}[{idx}].from"))?,
            to: parse_module(to_raw, &format!("{ctx}.{key}[{idx}].to"))?,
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
        let sub = entry
            .as_table()
            .ok_or_else(|| err(format!("stand_ins.{pkg}: expected table")))?;
        let sha256 = sub
            .get("sha256")
            .and_then(toml::Value::as_str)
            .ok_or_else(|| err(format!("stand_ins.{pkg}.sha256: required string")))?;
        let lake_table = sub
            .get("lakefile")
            .and_then(toml::Value::as_table)
            .ok_or_else(|| err(format!("stand_ins.{pkg}.lakefile: required table")))?;
        let stand_in = StandIn::new(sha256, lake_table)
            .map_err(|e: LakeError| err(format!("stand_ins.{pkg}: {e}")))?;
        let _ = stand_ins.insert(pkg.clone(), stand_in);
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
        let name = sub
            .get("name")
            .and_then(toml::Value::as_str)
            .ok_or_else(|| err(format!("{ctx}.name: required string")))?
            .to_owned();
        if !class_names.insert(name.clone()) {
            return Err(err(format!("{ctx}: duplicate class {name:?}")));
        }
        classes.push(ClassRule {
            name,
            selector: parse_selector(sub, &ctx)?,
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
        let name = sub
            .get("name")
            .and_then(toml::Value::as_str)
            .ok_or_else(|| err(format!("{ctx}.name: required string")))?
            .to_owned();
        let allows: BTreeSet<String> = opt_string_vec(sub, "allows", &ctx)?.into_iter().collect();
        for cls in &allows {
            if !class_names.contains(cls) {
                return Err(err(format!("{ctx}.allows: unknown class {cls:?}")));
            }
        }
        lanes.push(LaneRule {
            name,
            selector: parse_selector(sub, &ctx)?,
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
        let name = sub
            .get("name")
            .and_then(toml::Value::as_str)
            .ok_or_else(|| err(format!("{ctx}.name: required string")))?
            .to_owned();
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
                Some(parse_selector(t, &format!("{ctx}.except_from"))?)
            }
        };
        rules.push(NoEdgeRule {
            name,
            from: parse_selector(from_tbl, &format!("{ctx}.from"))?,
            to: parse_selector(to_tbl, &format!("{ctx}.to"))?,
            except_from,
            allow_anchors: sub
                .get("allow_anchors")
                .and_then(toml::Value::as_bool)
                .unwrap_or(false),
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
        let name = sub
            .get("name")
            .and_then(toml::Value::as_str)
            .ok_or_else(|| err(format!("{ctx}.name: required string")))?
            .to_owned();
        let from_anchors = sub
            .get("from_anchors")
            .and_then(toml::Value::as_bool)
            .unwrap_or(false);
        let from = match sub.get("from") {
            None => None,
            Some(v) => {
                let t = v
                    .as_table()
                    .ok_or_else(|| err(format!("{ctx}.from: expected table")))?;
                Some(parse_selector(t, &format!("{ctx}.from"))?)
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
                Some(parse_selector(t, &format!("{ctx}.stop_at"))?)
            }
        };
        rules.push(NoPathRule {
            name,
            from_anchors,
            from,
            to: parse_selector(to_tbl, &format!("{ctx}.to"))?,
            stop_at,
        });
    }
    Ok(rules)
}

impl Policy {
    /// Parses a boundary policy TOML document.
    ///
    /// # Errors
    ///
    /// [`PolicyError`] when the TOML is invalid or violates the policy schema.
    pub fn parse(source: &str) -> Result<Self, PolicyError> {
        let root: toml::Table =
            toml::from_str(source).map_err(|e| err(format!("policy TOML: {e}")))?;
        let stand_ins = parse_stand_ins(&root)?;
        let (classes, class_names) = parse_classes(&root)?;
        let lanes = parse_lanes(&root, &class_names)?;
        let no_edges = parse_no_edges(&root)?;
        let no_paths = parse_no_paths(&root)?;
        Ok(Self {
            stand_ins,
            classes,
            lanes,
            no_edges,
            no_paths,
            forbid_dangling: root
                .get("forbid_dangling")
                .and_then(toml::Value::as_bool)
                .unwrap_or(true),
            forbid_unread: root
                .get("forbid_unread")
                .and_then(toml::Value::as_bool)
                .unwrap_or(true),
        })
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
        violations: &mut Vec<Violation>,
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
                    violations.push(Violation::Lane {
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

    fn check_no_edges(&self, graph: &Graph, violations: &mut Vec<Violation>) {
        let anchors = graph.anchors();
        for rule in &self.no_edges {
            let from_set = rule.from.select(graph);
            let to_set = rule.to.select(graph);
            let exempt_set = rule.except_from.as_ref().map(|sel| sel.select(graph));
            for from in from_set.iter() {
                if exempt_set.as_ref().is_some_and(|ex| ex.contains(from)) {
                    continue;
                }
                let Some(Node::Module {
                    name: from_name, ..
                }) = graph.node(from)
                else {
                    continue;
                };
                if rule.allow_anchors && anchors.contains(from_name) {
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
                    violations.push(Violation::NoEdge {
                        rule: rule.name.clone(),
                        from: from_name.as_str().to_owned(),
                        to: to_name.as_str().to_owned(),
                    });
                }
            }
        }
    }

    fn check_no_paths(&self, graph: &Graph, violations: &mut Vec<Violation>) {
        let anchors = graph.anchors();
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
                if let Some(chain) = reach.path(target) {
                    let path = chain.into_iter().filter_map(|id| graph.label(id)).collect();
                    violations.push(Violation::NoPath {
                        rule: rule.name.clone(),
                        path,
                    });
                }
            }
        }
    }

    /// Evaluates every rule in this policy against `graph`.
    #[must_use]
    pub fn check(&self, graph: &Graph) -> Report {
        let mut violations = Vec::new();
        let node_classes = self.classify_nodes(graph);
        let (workspace_edges, lane_checked) =
            self.check_lanes(graph, &node_classes, &mut violations);
        self.check_no_edges(graph, &mut violations);
        self.check_no_paths(graph, &mut violations);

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
                violations.push(Violation::Dangling {
                    from: from_name.as_str().to_owned(),
                    import: dangling.module.as_str().to_owned(),
                    detail: format!("{:?}", dangling.resolution),
                });
            }
        }

        if self.forbid_unread {
            for id in graph.ids() {
                if graph.unread(id)
                    && let Some(label) = graph.label(id)
                {
                    violations.push(Violation::Unread { module: label });
                }
            }
        }

        Report {
            nodes: graph.len(),
            workspace_edges,
            lane_checked,
            violations,
        }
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
    /// Violations found (empty means the policy holds).
    pub violations: Vec<Violation>,
}

impl Report {
    /// Whether zero violations were found.
    #[must_use]
    pub const fn is_ok(&self) -> bool {
        self.violations.is_empty()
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
}
