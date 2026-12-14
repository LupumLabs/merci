//! Language-independent reconciliation of caller-encoded records.
//!
//! JSON metadata merges structurally; ordered histories retain the complete
//! target and replay only the source suffix. The caller owns source binding,
//! derived-field policy, cryptographic commitments and evidence review. Lean
//! proof records and Rust proof records use the same machinery.

use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
};

/// Caller-owned ceilings for structural metadata input.
#[derive(Clone, Copy, Debug)]
pub struct JsonLimits {
    /// Maximum nesting depth, with the root at depth zero.
    pub depth: usize,
    /// Maximum JSON values across all input trees, including unchanged trees.
    pub nodes: usize,
}

/// A reconciliation refusal. Record positions refer to ordered input slices.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// JSON input exceeds the caller's node ceiling.
    Nodes,
    /// JSON input exceeds the caller's depth ceiling.
    Depth,
    /// Base, target, source and receipt together exceed the row ceiling.
    Rows,
    /// Both branches changed the same semantic location incompatibly.
    Conflict(Vec<String>),
    /// An identity-keyed array repeats an id.
    DuplicateId(Vec<String>, String),
    /// The source no longer begins with the complete base history.
    SourceHistory(usize),
    /// A base record is absent or changed in the target.
    MissingBase(usize),
    /// A receipt does not bind the exact source and target records.
    Relocation(usize),
    /// Retained base records were reordered or mapped to the same target slot.
    HistoryOrder(usize),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Conflict(path) => write!(f, "semantic conflict at {}", path.join("/")),
            _ => write!(f, "record reconciliation refused: {self:?}"),
        }
    }
}
impl std::error::Error for Error {}

// Keep one iterator per nesting level instead of allocating a vector of every
// node's children. Reserve each container's child count before indexing ids or
// descending, so a wide rejected input cannot expand the traversal frontier.
enum Children<'a> {
    Object(serde_json::map::Iter<'a>),
    Array {
        entries: std::iter::Enumerate<std::slice::Iter<'a, Value>>,
        by_id: bool,
    },
}

impl<'a> Children<'a> {
    fn next(&mut self) -> Option<(String, &'a Value)> {
        match self {
            Self::Object(entries) => entries.next().map(|(key, value)| (key.clone(), value)),
            Self::Array { entries, by_id } => entries.next().map(|(position, value)| {
                let segment = if *by_id {
                    value
                        .get("id")
                        .and_then(Value::as_str)
                        .map_or_else(|| position.to_string(), str::to_owned)
                } else {
                    position.to_string()
                };
                (segment, value)
            }),
        }
    }
}

fn children<'a>(
    value: &'a Value,
    path: &[String],
    remaining: &mut usize,
    limits: JsonLimits,
) -> Result<Option<Children<'a>>, Error> {
    let count = match value {
        Value::Object(values) => values.len(),
        Value::Array(values) => values.len(),
        _ => 0,
    };
    if count == 0 {
        return Ok(None);
    }
    *remaining = remaining.checked_sub(count).ok_or(Error::Nodes)?;
    if path.len() >= limits.depth {
        return Err(Error::Depth);
    }
    match value {
        Value::Object(values) => Ok(Some(Children::Object(values.iter()))),
        Value::Array(values) => {
            let by_id = keyed(values);
            if by_id {
                let _ = index(values, path)?;
            }
            Ok(Some(Children::Array {
                entries: values.iter().enumerate(),
                by_id,
            }))
        }
        _ => Ok(None),
    }
}

fn inspect(inputs: &[Option<&Value>], limits: JsonLimits) -> Result<(), Error> {
    let mut remaining = limits.nodes;
    for value in inputs.iter().flatten() {
        remaining = remaining.checked_sub(1).ok_or(Error::Nodes)?;
        let mut path = Vec::new();
        let mut stack = Vec::new();
        if let Some(frame) = children(value, &path, &mut remaining, limits)? {
            stack.push(frame);
        }
        while let Some(frame) = stack.last_mut() {
            if let Some((segment, value)) = frame.next() {
                path.push(segment);
                if let Some(frame) = children(value, &path, &mut remaining, limits)? {
                    stack.push(frame);
                } else {
                    let _ = path.pop();
                }
            } else {
                let _ = stack.pop();
                let _ = path.pop();
            }
        }
    }
    Ok(())
}

fn keyed(values: &[Value]) -> bool {
    values
        .iter()
        .all(|v| v.get("id").and_then(Value::as_str).is_some())
}

fn index<'a>(values: &'a [Value], path: &[String]) -> Result<BTreeMap<&'a str, &'a Value>, Error> {
    let mut result = BTreeMap::new();
    for value in values {
        if let Some(id) = value.get("id").and_then(Value::as_str)
            && result.insert(id, value).is_some()
        {
            return Err(Error::DuplicateId(path.to_vec(), id.to_owned()));
        }
    }
    Ok(result)
}

fn descend(
    base: Option<&Value>,
    target: Option<&Value>,
    source: Option<&Value>,
    path: &mut Vec<String>,
    derived: &impl Fn(&[String]) -> bool,
) -> Result<Option<Value>, Error> {
    // Preflight validates every subtree, including those copied unchanged.
    if source == base || source == target {
        return Ok(target.cloned());
    }
    if let (Some(Value::Object(b)), Some(Value::Object(t)), Some(Value::Object(s))) =
        (base, target, source)
    {
        let mut result = serde_json::Map::new();
        let keys: BTreeSet<_> = b.keys().chain(t.keys()).chain(s.keys()).collect();
        for key in keys {
            path.push(key.clone());
            let merged = descend(b.get(key), t.get(key), s.get(key), path, derived)?;
            let _ = path.pop();
            if let Some(value) = merged {
                let _ = result.insert(key.clone(), value);
            }
        }
        return Ok(Some(Value::Object(result)));
    }
    if let (Some(Value::Array(b)), Some(Value::Array(t)), Some(Value::Array(s))) =
        (base, target, source)
        && keyed(b)
        && keyed(t)
        && keyed(s)
    {
        let (bm, tm, sm) = (index(b, path)?, index(t, path)?, index(s, path)?);
        let mut ids = t
            .iter()
            .filter_map(|v| v["id"].as_str())
            .collect::<Vec<_>>();
        ids.extend(
            s.iter()
                .filter_map(|v| v["id"].as_str())
                .filter(|id| !tm.contains_key(id)),
        );
        let mut result = Vec::new();
        for id in ids {
            path.push(id.to_owned());
            let merged = descend(
                bm.get(id).copied(),
                tm.get(id).copied(),
                sm.get(id).copied(),
                path,
                derived,
            )?;
            let _ = path.pop();
            if let Some(value) = merged {
                result.push(value);
            }
        }
        return Ok(Some(Value::Array(result)));
    }
    if target == base {
        return Ok(source.cloned());
    }
    // This is a placeholder chosen ONLY under the caller's explicit policy.
    // The frontend must derive and validate the actual value before adoption.
    if target.is_some() && source.is_some() && derived(path) {
        return Ok(target.cloned());
    }
    Err(Error::Conflict(path.clone()))
}

/// Merge metadata without writing files or choosing between competing semantics.
///
/// Objects merge by key; arrays of objects with string `id` fields merge by id,
/// retaining target order and appending source additions. Other arrays are atomic.
/// `derived` explicitly identifies fields the caller will recompute; on a conflict
/// at such a field, the target value is retained as a placeholder.
///
/// # Errors
/// Refuses exhausted input ceilings, duplicate ids in any input keyed array, and
/// competing semantic edits, including deletion against an edit.
pub fn merge_json(
    base: Option<&Value>,
    target: Option<&Value>,
    source: Option<&Value>,
    limits: JsonLimits,
    derived: &impl Fn(&[String]) -> bool,
) -> Result<Option<Value>, Error> {
    inspect(&[base, target, source], limits)?;
    descend(base, target, source, &mut Vec::new(), derived)
}

/// One complete, caller-encoded event. Slice position is its sequence number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry<T> {
    /// Stable record group, such as a proof claim or declaration identity.
    pub group: String,
    /// Complete record, or a digest whose adequacy the caller owns.
    pub value: T,
}

/// An explicit mapping retained from a previous replay.
#[derive(Clone, Debug)]
pub struct Relocation<T> {
    /// Position in the original source history.
    pub source_position: usize,
    /// Position in the retained target history.
    pub target_position: usize,
    /// Exact original record at `source_position`.
    pub source_entry: Entry<T>,
    /// Exact retained record at `target_position` after the previous replay.
    pub target_entry: Entry<T>,
}

/// A validated replay plan borrowing the exact input histories.
#[derive(Debug)]
pub struct Replay<'a, T> {
    target: &'a [Entry<T>],
    source: &'a [Entry<T>],
    base_len: usize,
}
impl<'a, T> Replay<'a, T> {
    /// The entire target prefix, retained unchanged.
    #[must_use]
    pub const fn target(&self) -> &'a [Entry<T>] {
        self.target
    }

    /// Source suffix to replay after the retained target.
    #[must_use]
    pub fn additions(&self) -> &'a [Entry<T>] {
        &self.source[self.base_len..]
    }

    /// Original source position, new target position, and unmodified source row.
    pub fn positions(&self) -> impl Iterator<Item = (usize, usize, &'a Entry<T>)> {
        self.additions()
            .iter()
            .enumerate()
            .map(|(i, row)| (self.base_len + i, self.target.len() + i, row))
    }
}

/// Plan an append-only replay, including a source base integrated in an earlier
/// step.
///
/// Relocations must bind exact records on both sides; their retained target
/// positions must be strictly increasing, so no event can disappear or coalesce.
/// An explicit relocation takes precedence over an equal row at the old position.
/// The caller constructs dated/provenance-bearing new rows and their commitments.
///
/// ```
/// use merci::audit::reconcile::{Entry, plan_replay};
/// let record = |value| Entry { group: "Petri.prepare".to_owned(), value };
/// let base = vec![record(0)];
/// let target = vec![record(0), record(1)];
/// let source = vec![record(0), record(2)];
/// let plan = plan_replay(&base, &target, &source, &[], 16)?;
/// assert_eq!(plan.target(), target);
/// assert_eq!(plan.additions(), &[record(2)]);
/// # Ok::<(), merci::audit::reconcile::Error>(())
/// ```
///
/// # Errors
/// Refuses resource exhaustion, rewritten source history, missing or reordered
/// base records, and stale, duplicate or forged relocation entries.
pub fn plan_replay<'a, T: Eq>(
    base: &'a [Entry<T>],
    target: &'a [Entry<T>],
    source: &'a [Entry<T>],
    prior: &[Relocation<T>],
    row_limit: usize,
) -> Result<Replay<'a, T>, Error> {
    let total = base
        .len()
        .checked_add(target.len())
        .and_then(|n| n.checked_add(source.len()))
        .and_then(|n| n.checked_add(prior.len()))
        .ok_or(Error::Rows)?;
    if total > row_limit {
        return Err(Error::Rows);
    }
    for (i, row) in base.iter().enumerate() {
        if source.get(i) != Some(row) {
            return Err(Error::SourceHistory(i));
        }
    }
    let mut mappings = BTreeMap::new();
    for mapping in prior {
        let i = mapping.source_position;
        if base.get(i) != Some(&mapping.source_entry)
            || target.get(mapping.target_position) != Some(&mapping.target_entry)
            || mapping.source_entry.group != mapping.target_entry.group
            || mappings.insert(i, mapping.target_position).is_some()
        {
            return Err(Error::Relocation(i));
        }
    }
    let mut previous = None;
    for (i, row) in base.iter().enumerate() {
        let retained = mappings
            .get(&i)
            .copied()
            .or_else(|| (target.get(i) == Some(row)).then_some(i))
            .ok_or(Error::MissingBase(i))?;
        if previous.is_some_and(|p| retained <= p) {
            return Err(Error::HistoryOrder(i));
        }
        previous = Some(retained);
    }
    Ok(Replay {
        target,
        source,
        base_len: base.len(),
    })
}

#[cfg(test)]
mod tests;
