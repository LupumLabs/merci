//! merci.dev: static pages rendered from evaluated projects.
//!
//! Rendering is a pure function of the evaluation: the same records and pins
//! produce the same bytes. Every value from a manifest or record passes
//! through [`escape`]. A page is a header of tallies generated from the
//! evaluation over collapsed groups of one-line rows, one row per claim,
//! check, theorem, link, or file, so it reads the same at five claims or ten
//! thousand. Groups and rows are `<details>`, so pages work without script;
//! `merci.js` adds search, tally filters, and deep links. Each project's
//! `status.json` carries the same answers for machines.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use wills::less::{Cone, Less, Unreached, Withheld};
use wills::{
    AXIOM_CEILING, Artifact, AssumptionId, Check, Claim, ClaimId, ClaimStatus, ComponentId,
    ComponentKind, Configuration, CorrespondenceId, CorrespondenceMethod, Drift, Evaluator,
    Evidence, EvidenceId, EvidenceState, Freshness, Impact, LeanModule, Outcome, Pin, Project,
    RelPath, Revision, Sha256, Subject, SupportEval, SupportStatus, Visibility,
};

mod ledger;
pub use ledger::{
    LEDGER_VIEW_SCHEMA, MAX_LEDGER_TITLE_BYTES, MAX_LEDGER_VIEW_BYTES, render_ledger,
    render_ledger_with_policies, render_ledger_with_policy,
};

/// Version of the `status.json` format.
pub const STATUS_SCHEMA: u32 = 1;

/// One project to render, with an optional pin move to show.
pub struct Page<'a> {
    /// The project under its default target.
    pub evaluator: &'a Evaluator<'a>,
    /// A concrete move of the pin and its impact.
    pub moved: Option<(Revision, Impact)>,
}

/// Escapes text for HTML element content and quoted attribute values.
#[must_use]
pub fn escape(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for char in text.chars() {
        match char {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            other => out.push(other),
        }
    }
    out
}

const STYLE: &str = include_str!("style.css");
const SCRIPT: &str = include_str!("merci.js");
const THEME_BOOT_SCRIPT: &str = "(function(){try{var k=localStorage.getItem('lupum.theme');var d=k==='dark'||(k!=='light'&&window.matchMedia&&window.matchMedia('(prefers-color-scheme: dark)').matches);if(k==='dark'||k==='light'){document.documentElement.setAttribute('data-theme',k);}if(d){var m=document.querySelector('meta[name=\"theme-color\"]');if(m)m.setAttribute('content','#121619');}}catch(e){}})();";

fn path(text: &str) -> RelPath {
    RelPath::new(text).expect("site paths are relative")
}

/// Every file of the site: `style.css`, `merci.js`, `index.html`, and per
/// public project `<project>/index.html` and `<project>/status.json`. A
/// private project is left out entirely: the site is static and public, so
/// nothing of a private project may reach it.
#[must_use]
pub fn render(pages: &[Page<'_>]) -> Vec<(RelPath, String)> {
    let public: Vec<&Page<'_>> = pages
        .iter()
        .filter(|page| page.evaluator.project().visibility == Visibility::Public)
        .collect();
    let mut files = vec![
        (path("style.css"), STYLE.to_owned()),
        (path("merci.js"), SCRIPT.to_owned()),
        (path("index.html"), index(&public)),
    ];
    for page in public {
        let view = View::new(page);
        let id = &view.project.id;
        // The page names the digest of the status document it was built
        // with, so it never records one from another build.
        let status = view.json();
        let digest = Sha256::of(status.as_bytes());
        files.push((path(&format!("{id}/index.html")), view.html(&digest)));
        files.push((path(&format!("{id}/status.json")), status));
    }
    files
}

/// A page. `project` marks a project page, whose script records its
/// `status.json` as a run when the document has the given digest.
fn frame(
    title: &str,
    depth: usize,
    project: Option<(&str, &Sha256)>,
    crumbs: &str,
    status: &str,
    body: &str,
) -> String {
    let main_attrs = project.map_or_else(String::new, |(id, digest)| {
        format!(
            " data-project=\"{}\" data-status-sha256=\"{digest}\"",
            escape(id)
        )
    });
    frame_with_main_attrs(title, depth, &main_attrs, crumbs, status, body)
}

fn frame_with_main_attrs(
    title: &str,
    depth: usize,
    main_attrs: &str,
    crumbs: &str,
    status: &str,
    body: &str,
) -> String {
    let up = "../".repeat(depth);
    format!(
        "<!doctype html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n\
         <meta name=\"viewport\" content=\"width=device-width, initial-scale=1, viewport-fit=cover\">\n\
         <meta name=\"theme-color\" content=\"#f4f1e9\">\n\
         <title>{title}</title>\n\
         <script>{THEME_BOOT_SCRIPT}</script>\n\
         <link rel=\"stylesheet\" href=\"{up}style.css\">\n\
         <script src=\"{up}merci.js\" defer></script>\n</head>\n<body>\n\
         <header class=\"top\" id=\"top\"><div class=\"bar\">\
         <nav class=\"crumbs\" aria-label=\"Location\"><a class=\"home\" href=\"{up}index.html\">merci</a>{crumbs}</nav>\
         <input class=\"search\" id=\"q\" type=\"search\" placeholder=\"Search ids, theorems, files\" \
         aria-label=\"Search this page\" autocomplete=\"off\" spellcheck=\"false\" hidden>\
         <span class=\"found\" id=\"found\" aria-live=\"polite\"></span>\
         <button type=\"button\" class=\"theme-toggle\" id=\"theme-toggle\" data-theme-toggle \
         aria-pressed=\"false\" aria-label=\"Switch to dark theme\" hidden>Dark</button></div>\n\
         <nav class=\"status\" aria-label=\"Standing\">{status}</nav></header>\n\
         <main{main_attrs}>\n{body}</main>\n</body>\n</html>\n",
        title = escape(title),
    )
}

/// A standing drawn as a shape, so it never rests on color alone: circles
/// hold or could after a rerun, squares are gaps or failures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mark {
    Holds,
    Partial,
    Pending,
    Gap,
    Fails,
    /// Neither standing nor failing: a declaration no claim rests on.
    Idle,
}

impl Mark {
    const fn token(self) -> &'static str {
        match self {
            Self::Holds => "holds",
            Self::Partial => "partial",
            Self::Pending => "pending",
            Self::Gap => "gap",
            Self::Fails => "fails",
            Self::Idle => "idle",
        }
    }

    const fn claim(status: ClaimStatus) -> Self {
        match status {
            ClaimStatus::Supported => Self::Holds,
            ClaimStatus::Suspended => Self::Pending,
            ClaimStatus::Open => Self::Gap,
            ClaimStatus::ModelOnly => Self::Partial,
            ClaimStatus::Unsupported => Self::Fails,
        }
    }

    const fn support(status: SupportStatus) -> Self {
        match status {
            SupportStatus::Holds => Self::Holds,
            SupportStatus::Pending => Self::Pending,
            SupportStatus::Open => Self::Gap,
            SupportStatus::ModelOnly => Self::Partial,
            SupportStatus::Fails | SupportStatus::Inapplicable => Self::Fails,
        }
    }

    const fn evidence(state: &EvidenceState) -> Self {
        if !state.applies {
            return Self::Fails;
        }
        match (&state.freshness, &state.outcome) {
            (Freshness::Current, Some(Outcome::Pass { .. })) => Self::Holds,
            (Freshness::Current, Some(Outcome::Open { .. })) => Self::Gap,
            (Freshness::Current, Some(Outcome::Fail { .. } | Outcome::Refused { .. })) => {
                Self::Fails
            }
            _ => Self::Pending,
        }
    }

    /// Whether a tally with this mark belongs with what needs attention.
    const fn alarming(self) -> bool {
        !matches!(self, Self::Holds | Self::Idle)
    }

    fn html(self) -> String {
        format!(
            "<span class=\"mark m-{}\" aria-hidden=\"true\"></span>",
            self.token()
        )
    }
}

const fn status_token(status: ClaimStatus) -> &'static str {
    match status {
        ClaimStatus::Supported => "supported",
        ClaimStatus::Suspended => "suspended",
        ClaimStatus::Open => "open",
        ClaimStatus::ModelOnly => "model-only",
        ClaimStatus::Unsupported => "unsupported",
    }
}

const fn freshness_token(freshness: &Freshness) -> &'static str {
    match freshness {
        Freshness::Current => "current",
        Freshness::Stale(_) => "stale",
        Freshness::Missing => "never-run",
    }
}

fn plural(count: usize, one: &str, many: &str) -> String {
    format!("{count} {}", if count == 1 { one } else { many })
}

fn freshness_text(freshness: &Freshness) -> String {
    match freshness {
        Freshness::Current => "current".into(),
        Freshness::Stale(drift) => format!("stale, {}", plural(drift.len(), "change", "changes")),
        Freshness::Missing => "never run".into(),
    }
}

fn code(text: &str) -> String {
    format!("<code>{}</code>", escape(text))
}

fn digest(value: &Sha256) -> String {
    let full = value.to_string();
    format!(
        "<code class=\"hash\" data-full=\"{full}\" title=\"sha256 {full}\">{}</code>",
        &full[..12]
    )
}

fn maybe_digest(value: Option<&Sha256>) -> String {
    value.map_or_else(|| "<span class=\"none\">absent</span>".into(), digest)
}

fn none() -> String {
    "<span class=\"none\">none</span>".into()
}

fn list(items: impl IntoIterator<Item = String>) -> String {
    let items: Vec<String> = items.into_iter().collect();
    if items.is_empty() {
        none()
    } else {
        format!("<span class=\"list\">{}</span>", items.join(""))
    }
}

fn anchor(kind: &str, id: &str) -> String {
    format!("{kind}-{}", escape(id))
}

fn reference(kind: &str, id: &str) -> String {
    format!(
        "<a class=\"ref\" href=\"#{}\"><code>{}</code></a>",
        anchor(kind, id),
        escape(id)
    )
}

fn claim_ref(id: &ClaimId) -> String {
    reference("claim", id.as_str())
}

fn evidence_ref(id: &EvidenceId) -> String {
    reference("evidence", id.as_str())
}

const fn component_keyword(kind: ComponentKind) -> &'static str {
    match kind {
        ComponentKind::Crate => "crate",
        ComponentKind::Module => "mod",
        ComponentKind::Function => "fn",
        ComponentKind::External => "extern crate",
    }
}

fn configuration_text(configuration: &Configuration) -> String {
    let mut parts = Vec::new();
    if let Some(kani) = &configuration.kani {
        parts.push(format!("Kani {}", escape(kani)));
    }
    if let Some(charon) = &configuration.charon {
        parts.push(format!(
            "Charon {}{}",
            code(charon.commit.short()),
            charon
                .rustc
                .as_ref()
                .map_or_else(String::new, |rustc| format!(" on {}", code(rustc)))
        ));
    }
    if let Some(aeneas) = &configuration.aeneas {
        parts.push(format!("Aeneas {}", code(aeneas.commit.short())));
    }
    if let Some(lean) = &configuration.lean {
        parts.push(format!("Lean {}", escape(lean)));
    }
    if let Some(library) = &configuration.lean_library {
        parts.push(format!("Aeneas library {}", code(library.short())));
    }
    parts.push(
        configuration
            .pointer_width
            .map_or_else(|| "any width".into(), |width| format!("{width} only")),
    );
    parts.join(", ")
}

/// A count in the header. With script, a tally with a token filters the page
/// to the rows it counts, `in:<group> is:<token>`, and recounts them as the
/// search narrows; one without a token counts something other than rows and
/// only links to its group.
struct Tally {
    group: &'static str,
    token: Option<&'static str>,
    count: usize,
    one: &'static str,
    many: &'static str,
    state: String,
    mark: Mark,
}

impl Tally {
    fn html(&self) -> String {
        format!(
            "<a class=\"tally{attention}\" href=\"#{group}\"{filter} \
             data-one=\"{one}\" data-many=\"{many}\">{mark}<b>{count}</b> <span class=\"noun\">{noun}</span>{state}</a>",
            attention = if self.mark.alarming() {
                " attention"
            } else {
                ""
            },
            group = self.group,
            filter = self.token.map_or_else(String::new, |token| format!(
                " data-in=\"{}\" data-is=\"{token}\"",
                self.group
            )),
            one = self.one,
            many = self.many,
            mark = self.mark.html(),
            count = self.count,
            noun = if self.count == 1 { self.one } else { self.many },
            state = if self.state.is_empty() {
                String::new()
            } else {
                format!(" {}", self.state)
            },
        )
    }
}

/// Attention first, then what holds.
fn tallies(list: &[Tally]) -> String {
    let (attention, holding): (Vec<&Tally>, Vec<&Tally>) =
        list.iter().partition(|tally| tally.mark.alarming());
    let mut out: String = attention.iter().map(|tally| tally.html()).collect();
    if !attention.is_empty() && !holding.is_empty() {
        out.push_str("<span class=\"divide\" aria-hidden=\"true\"></span>");
    }
    out.extend(holding.iter().map(|tally| tally.html()));
    out
}

/// A collapsible group of rows with a column header.
fn group(id: &str, title: &str, open: bool, rows: usize, head: &str, body: &str) -> String {
    format!(
        "<details class=\"group\" id=\"{id}\"{open}><summary><h2>{title}</h2>\
         <span class=\"count\" data-total=\"{rows}\">{rows}</span></summary>\
         <div class=\"rows\">{head}{body}</div></details>\n",
        open = if open { " open" } else { "" },
    )
}

fn head(class: &str, labels: &[&str]) -> String {
    let cells: String = labels
        .iter()
        .map(|label| format!("<span>{label}</span>"))
        .collect();
    format!("<div class=\"cols head {class}\" aria-hidden=\"true\">{cells}</div>")
}

/// A row that opens: a one-line summary and a body of facts.
fn open_row(id: &str, tokens: &str, class: &str, summary: &str, body: &str) -> String {
    format!(
        "<details class=\"row\" id=\"{id}\" data-is=\"{tokens}\">\
         <summary class=\"cols unit {class}\">{summary}</summary><div class=\"body\">{body}</div></details>\n"
    )
}

/// A row that is only its line.
fn plain_row(id: Option<&str>, tokens: &str, class: &str, cells: &str) -> String {
    format!(
        "<div class=\"row plain cols unit {class}\"{} data-is=\"{tokens}\">{cells}</div>\n",
        id.map_or_else(String::new, |id| format!(" id=\"{id}\""))
    )
}

fn facts(items: &[(&str, String)]) -> String {
    let mut out = String::from("<dl class=\"facts\">");
    for (label, value) in items {
        let _ = write!(out, "<dt>{label}</dt><dd>{value}</dd>");
    }
    out.push_str("</dl>");
    out
}

fn index(pages: &[&Page<'_>]) -> String {
    let mut rows = String::new();
    for page in pages {
        let evaluator = page.evaluator;
        let project = evaluator.project();
        let statuses: Vec<ClaimStatus> = project
            .claims()
            .map(|claim| evaluator.claim(&claim.id).status)
            .collect();
        let worst = statuses.iter().min().copied();
        let tally: Vec<String> = [
            ClaimStatus::Unsupported,
            ClaimStatus::Open,
            ClaimStatus::ModelOnly,
            ClaimStatus::Suspended,
            ClaimStatus::Supported,
        ]
        .into_iter()
        .filter_map(|status| {
            let count = statuses.iter().filter(|item| **item == status).count();
            (count > 0).then(|| {
                format!(
                    "<span class=\"chip\">{}{count} {}</span>",
                    Mark::claim(status).html(),
                    status.as_str()
                )
            })
        })
        .collect();
        let id = escape(project.id.as_str());
        let cells = format!(
            "{mark}<a class=\"id\" href=\"{id}/index.html\">{name}</a>{rev}<span>{summary}</span><span class=\"list\">{tally}</span>",
            mark = worst.map_or_else(|| Mark::Pending.html(), |status| Mark::claim(status).html()),
            name = escape(&project.name),
            rev = digest_revision(&project.pin.revision),
            summary = escape(&project.summary),
            tally = tally.join(""),
        );
        rows.push_str(&plain_row(
            Some(&anchor("project", project.id.as_str())),
            worst.map_or("", status_token),
            "c-project",
            &cells,
        ));
    }
    let body = group(
        "projects",
        "Projects",
        true,
        pages.len(),
        &head("c-project", &["", "project", "pin", "", "claims"]),
        &rows,
    );
    frame("Merci", 0, None, "", "", &body)
}

fn digest_revision(revision: &Revision) -> String {
    format!(
        "<code class=\"hash\" data-full=\"{full}\" title=\"{full}\">{short}</code>",
        full = escape(revision.as_str()),
        short = escape(revision.short()),
    )
}

/// One project's page, with every reverse edge it shows computed once.
struct View<'a> {
    evaluator: &'a Evaluator<'a>,
    project: &'a Project,
    moved: Option<&'a (Revision, Impact)>,
    /// What changing each pinned file alone would make run again.
    files: Vec<(&'a RelPath, &'a Sha256, Impact)>,
    /// Claims each piece of evidence speaks for.
    users: BTreeMap<EvidenceId, BTreeSet<ClaimId>>,
    /// Components relying on each claim.
    relied_by: BTreeMap<ClaimId, Vec<ComponentId>>,
    /// Implementation claims each model claim is carried to.
    carried: BTreeMap<ClaimId, Vec<(ClaimId, CorrespondenceId)>>,
    /// Claims each correspondence carries a model claim to.
    links: BTreeMap<CorrespondenceId, Vec<ClaimId>>,
    /// Claims each assumption is a premise of.
    assumed_by: BTreeMap<AssumptionId, BTreeSet<ClaimId>>,
    /// Lean evidence whose proofs are not known complete.
    unsettled: BTreeSet<EvidenceId>,
    /// What each claim rests on, from the recorded declaration graphs.
    cones: BTreeMap<ClaimId, Cone>,
    /// Declarations no claim rests on, by module; empty while withheld.
    unreached: Vec<Unreached>,
    /// Why the unreached report is withheld, if it is.
    withheld: Option<Withheld>,
}

impl<'a> View<'a> {
    fn new(page: &'a Page<'a>) -> Self {
        let evaluator = page.evaluator;
        let project = evaluator.project();
        let pin = &project.pin;
        let files = pin
            .files
            .iter()
            .map(|(path, digest)| (path, digest, evaluator.impact(&changed_pin(pin, path))))
            .collect();
        let mut users: BTreeMap<EvidenceId, BTreeSet<ClaimId>> = BTreeMap::new();
        let mut carried: BTreeMap<ClaimId, Vec<(ClaimId, CorrespondenceId)>> = BTreeMap::new();
        let mut links: BTreeMap<CorrespondenceId, Vec<ClaimId>> = BTreeMap::new();
        let mut assumed_by: BTreeMap<AssumptionId, BTreeSet<ClaimId>> = BTreeMap::new();
        for claim in project.claims() {
            for support in &evaluator.claim(&claim.id).supports {
                let evidence = match support {
                    SupportEval::Checked { evidence, .. }
                    | SupportEval::Theorem { evidence, .. } => Some(evidence),
                    SupportEval::ViaModel {
                        claim: model,
                        correspondence,
                        evidence,
                        ..
                    } => {
                        carried
                            .entry(model.clone())
                            .or_default()
                            .push((claim.id.clone(), correspondence.clone()));
                        links
                            .entry(correspondence.clone())
                            .or_default()
                            .push(claim.id.clone());
                        evidence.as_ref()
                    }
                };
                if let Some(evidence) = evidence {
                    users
                        .entry(evidence.clone())
                        .or_default()
                        .insert(claim.id.clone());
                }
                for assumption in evaluator.assumptions(&claim.id, support) {
                    assumed_by
                        .entry(assumption)
                        .or_default()
                        .insert(claim.id.clone());
                }
            }
            for assumption in &claim.assumes {
                assumed_by
                    .entry(assumption.clone())
                    .or_default()
                    .insert(claim.id.clone());
            }
        }
        let mut relied_by: BTreeMap<ClaimId, Vec<ComponentId>> = BTreeMap::new();
        for component in project.components() {
            for claim in evaluator.relied_on(&component.id) {
                relied_by
                    .entry(claim)
                    .or_default()
                    .push(component.id.clone());
            }
        }
        let less = Less::new(evaluator);
        let pruning = less.unreached();
        Self {
            evaluator,
            project,
            moved: page.moved.as_ref(),
            files,
            users,
            relied_by,
            carried,
            links,
            assumed_by,
            unsettled: evaluator.unsettled_lean().into_iter().collect(),
            cones: less.cones(),
            unreached: pruning.clone().unwrap_or_default(),
            withheld: pruning.err(),
        }
    }

    fn result_text(&self, id: &EvidenceId) -> String {
        let state = self.evaluator.evidence(id);
        match &state.outcome {
            None => "never run".into(),
            Some(Outcome::Pass {
                checks: Some(checks),
                ..
            }) => format!("pass, {checks} checks"),
            Some(Outcome::Pass { theorems, .. }) if !theorems.is_empty() => {
                format!("pass, {}", plural(theorems.len(), "theorem", "theorems"))
            }
            Some(Outcome::Pass { .. }) => match self.evaluator.record(id) {
                Some(record) if !record.outputs.is_empty() => format!(
                    "pass, reproduces {}",
                    plural(record.outputs.len(), "file", "files")
                ),
                _ => "pass".into(),
            },
            Some(Outcome::Open {
                sorry, unfinished, ..
            }) => format!(
                "open, {} sorry{}",
                sorry.len(),
                if unfinished.is_empty() {
                    String::new()
                } else {
                    format!(", {} unfinished", unfinished.len())
                }
            ),
            Some(outcome) => outcome.verdict().into(),
        }
    }

    /// Mark, result, and freshness when it is not current.
    fn evidence_brief(&self, id: &EvidenceId) -> String {
        let state = self.evaluator.evidence(id);
        let mut out = format!(
            "<span class=\"brief\">{}{}",
            Mark::evidence(state).html(),
            self.result_text(id)
        );
        if !matches!(state.freshness, Freshness::Current) {
            let _ = write!(out, ", {}", freshness_text(&state.freshness));
        }
        if !state.applies {
            out.push_str(", for another target");
        }
        out.push_str("</span>");
        out
    }

    fn claim_brief(&self, id: &ClaimId) -> String {
        let status = self.evaluator.claim(id).status;
        format!(
            "{} <span class=\"brief\">{}{}</span>",
            claim_ref(id),
            Mark::claim(status).html(),
            status.as_str()
        )
    }

    fn assumption_refs(&self, ids: impl IntoIterator<Item = AssumptionId>) -> String {
        list(ids.into_iter().map(|id| {
            let title = self
                .project
                .assumption(&id)
                .map_or_else(String::new, |assumption| escape(&assumption.statement));
            format!(
                "<a class=\"ref\" href=\"#{}\" title=\"{title}\"><code>{}</code></a>",
                anchor("assumption", id.as_str()),
                escape(id.as_str())
            )
        }))
    }

    fn tallies(&self) -> Vec<Tally> {
        let mut out = Vec::new();
        let statuses: Vec<ClaimStatus> = self
            .project
            .claims()
            .map(|claim| self.evaluator.claim(&claim.id).status)
            .collect();
        for status in [
            ClaimStatus::Unsupported,
            ClaimStatus::Open,
            ClaimStatus::ModelOnly,
            ClaimStatus::Suspended,
            ClaimStatus::Supported,
        ] {
            let count = statuses.iter().filter(|item| **item == status).count();
            if count > 0 {
                out.push(Tally {
                    group: "claims",
                    token: Some(status_token(status)),
                    count,
                    one: "claim",
                    many: "claims",
                    state: status.as_str().into(),
                    mark: Mark::claim(status),
                });
            }
        }
        let states: Vec<&EvidenceState> = self
            .project
            .evidence()
            .map(|evidence| self.evaluator.evidence(&evidence.id))
            .collect();
        let check = |token: &'static str, state: &str, mark: Mark, count: usize| Tally {
            group: "evidence",
            token: Some(token),
            count,
            one: "check",
            many: "checks",
            state: state.into(),
            mark,
        };
        for (token, state, mark) in [
            ("fail", "failed", Mark::Fails),
            ("refused", "refused", Mark::Fails),
            ("open", "open", Mark::Gap),
        ] {
            let count = states
                .iter()
                .filter(|item| item.outcome.as_ref().map(Outcome::verdict) == Some(token))
                .count();
            if count > 0 {
                out.push(check(token, state, mark, count));
            }
        }
        let missing = states
            .iter()
            .filter(|item| item.freshness == Freshness::Missing)
            .count();
        if missing > 0 {
            out.push(check("never-run", "never run", Mark::Pending, missing));
        }
        let inapplicable = states.iter().filter(|item| !item.applies).count();
        if inapplicable > 0 {
            out.push(check(
                "inapplicable",
                "for another target",
                Mark::Fails,
                inapplicable,
            ));
        }
        if !self.unsettled.is_empty() {
            out.push(Tally {
                group: "evidence",
                token: Some("unsettled"),
                count: self.unsettled.len(),
                one: "Lean check",
                many: "Lean checks",
                state: "unsettled".into(),
                mark: Mark::Pending,
            });
        }
        let stale = states
            .iter()
            .filter(|item| matches!(item.freshness, Freshness::Stale(_)))
            .count();
        out.push(check(
            "stale",
            "stale",
            if stale == 0 {
                Mark::Holds
            } else {
                Mark::Pending
            },
            stale,
        ));
        let holding = states
            .iter()
            .filter(|item| Mark::evidence(item) == Mark::Holds)
            .count();
        if holding > 0 {
            out.push(check("holds", "passing", Mark::Holds, holding));
        }
        let sorry = self.evaluator.open_sorry().len() + self.evaluator.open_declarations().len();
        out.push(Tally {
            group: "lean",
            token: Some("sorry"),
            count: sorry,
            one: "sorry",
            many: "sorry",
            state: String::new(),
            mark: if sorry > 0 {
                Mark::Gap
            } else if self.unsettled.is_empty() {
                Mark::Holds
            } else {
                Mark::Pending
            },
        });
        let proved = self
            .theorem_rows()
            .iter()
            .filter(|(mark, _)| *mark == Mark::Holds)
            .count();
        if proved > 0 {
            out.push(Tally {
                group: "lean",
                token: Some("proved"),
                count: proved,
                one: "theorem",
                many: "theorems",
                state: "proved".into(),
                mark: Mark::Holds,
            });
        }
        let unreached: usize = self
            .unreached
            .iter()
            .map(|item| item.declarations.len())
            .sum();
        if unreached > 0 {
            out.push(Tally {
                group: "lean",
                token: Some("unreached"),
                count: unreached,
                one: "declaration",
                many: "declarations",
                state: "unreached".into(),
                mark: Mark::Idle,
            });
        }
        let marks: Vec<Mark> = self
            .project
            .correspondences()
            .map(|link| self.link_mark(&link.method))
            .collect();
        for (mark, state) in [
            (Mark::Fails, "failing"),
            (Mark::Gap, "open"),
            (Mark::Pending, "pending"),
        ] {
            let count = marks.iter().filter(|item| **item == mark).count();
            if count > 0 {
                out.push(Tally {
                    group: "links",
                    token: Some(mark.token()),
                    count,
                    one: "link",
                    many: "links",
                    state: state.into(),
                    mark,
                });
            }
        }
        if let Some((revision, impact)) = self.moved {
            out.push(Tally {
                group: "move",
                token: None,
                count: impact.rerun.len(),
                one: "check",
                many: "checks",
                state: format!("rerun at {}", escape(revision.short())),
                mark: if impact.rerun.is_empty() && impact.pending.is_empty() {
                    Mark::Holds
                } else {
                    Mark::Pending
                },
            });
        }
        out
    }

    fn link_mark(&self, method: &CorrespondenceMethod) -> Mark {
        match method {
            CorrespondenceMethod::Open(_) => Mark::Gap,
            CorrespondenceMethod::Generated(evidence) => {
                Mark::evidence(self.evaluator.evidence(evidence))
            }
        }
    }

    fn html(&self, status: &Sha256) -> String {
        let project = self.project;
        let crumbs = format!(
            "<span class=\"sep\" aria-hidden=\"true\">/</span>{name}\
             <code class=\"hash\" data-full=\"{rev}\" title=\"{origin} at {rev}\">{short}</code>\
             <a class=\"json\" href=\"status.json\">status.json</a>",
            name = match &project.workspace {
                // `web_url` admitted the workspace as page-safe, without a query.
                Some(workspace) => format!(
                    "<a class=\"project\" href=\"{}?rev={}\" title=\"Open in Marcellus: {}\">{}</a>",
                    escape(workspace),
                    escape(project.pin.revision.as_str()),
                    escape(&project.summary),
                    escape(&project.name)
                ),
                None => format!(
                    "<span class=\"project\" title=\"{}\">{}</span>",
                    escape(&project.summary),
                    escape(&project.name)
                ),
            },
            rev = escape(project.pin.revision.as_str()),
            origin = escape(&project.pin.origin),
            short = escape(project.pin.revision.short()),
        );
        let mut body = self.claims();
        if self.moved.is_some() {
            body.push_str(&self.movement());
        }
        body.push_str(&self.evidence());
        body.push_str(&self.lean());
        body.push_str(&self.links());
        body.push_str(&self.pin());
        body.push_str(&self.components());
        body.push_str(&self.models());
        body.push_str(&self.assumptions());
        body.push_str(&self.configurations());
        frame(
            &format!("{} on Merci", project.name),
            1,
            Some((project.id.as_str(), status)),
            &crumbs,
            &tallies(&self.tallies()),
            &body,
        )
    }

    fn subject(&self, claim: &Claim) -> String {
        match &claim.subject {
            Subject::Implementation { component, .. } => {
                let unit = self.project.component(component).expect("validated");
                format!(
                    "<span class=\"kw\">{}</span> {}",
                    component_keyword(unit.kind),
                    code(unit.item.as_str())
                )
            }
            Subject::Model { model, .. } => format!(
                "<span class=\"kw\">def</span> {}",
                code(
                    self.project
                        .model(model)
                        .expect("validated")
                        .declaration
                        .as_str()
                )
            ),
        }
    }

    fn support_label(&self, support: &SupportEval) -> (&'static str, &'static str) {
        match support {
            SupportEval::Checked { evidence, .. } => {
                let checker = self
                    .project
                    .evidence_item(evidence)
                    .expect("validated")
                    .check
                    .checker();
                (checker, checker)
            }
            SupportEval::ViaModel {
                evidence: Some(_), ..
            } => ("generated model", "generated-model"),
            SupportEval::ViaModel { evidence: None, .. } => ("unlinked model", "unlinked-model"),
            SupportEval::Theorem { .. } => ("lean", "lean"),
        }
    }

    fn claims(&self) -> String {
        let mut rows = String::new();
        let mut count = 0;
        for claim in self.project.claims() {
            count += 1;
            let eval = self.evaluator.claim(&claim.id);
            let mark = Mark::claim(eval.status);
            let mut tokens = vec![
                status_token(eval.status),
                mark.token(),
                match claim.subject {
                    Subject::Implementation { .. } => "implementation",
                    Subject::Model { .. } => "model",
                },
            ];
            let chips: String = if eval.supports.is_empty() {
                none()
            } else {
                eval.supports
                    .iter()
                    .map(|support| {
                        let (label, token) = self.support_label(support);
                        tokens.push(token);
                        format!(
                            "<span class=\"chip\">{}{label}</span>",
                            Mark::support(support.status()).html()
                        )
                    })
                    .collect()
            };
            let summary = format!(
                "{mark}<span class=\"id\">{id}</span><span class=\"about\">{about}</span>\
                 <span class=\"list\">{chips}</span><span class=\"state\">{state}</span>",
                mark = mark.html(),
                id = escape(claim.id.as_str()),
                about = self.subject(claim),
                state = eval.status.as_str(),
            );
            let mut body = format!(
                "<p class=\"statement unit\">{}</p>",
                escape(&claim.statement)
            );
            if eval.supports.is_empty() {
                body.push_str("<p class=\"none\">no support declared</p>");
            }
            for support in &eval.supports {
                body.push_str(&self.support(&claim.id, support));
            }
            let mut extra = Vec::new();
            if !eval.premises.is_empty() {
                extra.push((
                    "premises",
                    list(eval.premises.iter().map(|(id, _)| self.claim_brief(id))),
                ));
            }
            if let Some(targets) = self.carried.get(&claim.id) {
                extra.push((
                    "carried to",
                    list(targets.iter().map(|(target, link)| {
                        format!(
                            "{} by {}",
                            self.claim_brief(target),
                            reference("link", link.as_str())
                        )
                    })),
                ));
            }
            if let Some(cone) = self.cones.get(&claim.id)
                && !(cone.declarations.is_empty() && cone.ungraphed.is_empty())
            {
                extra.push((
                    "rests on",
                    format!(
                        "{} in {}{}{}",
                        plural(cone.declarations.len(), "declaration", "declarations"),
                        list(cone.modules.iter().map(|module| code(module.as_str()))),
                        if cone.ungraphed.is_empty() {
                            String::new()
                        } else {
                            format!(
                                ", incomplete until {} records a graph",
                                list(cone.ungraphed.iter().map(evidence_ref))
                            )
                        },
                        if cone.stale.is_empty() {
                            String::new()
                        } else {
                            format!(
                                ", from the stale graph of {}",
                                list(cone.stale.iter().map(evidence_ref))
                            )
                        }
                    ),
                ));
            }
            if let Some(components) = self.relied_by.get(&claim.id) {
                extra.push((
                    "relied on by",
                    list(
                        components
                            .iter()
                            .map(|id| reference("component", id.as_str())),
                    ),
                ));
            }
            if !extra.is_empty() {
                body.push_str(&facts(&extra));
            }
            rows.push_str(&open_row(
                &anchor("claim", claim.id.as_str()),
                &tokens.join(" "),
                "c-claim",
                &summary,
                &body,
            ));
        }
        group(
            "claims",
            "Claims",
            true,
            count,
            &head("c-claim", &["", "claim", "about", "supports", "standing"]),
            &rows,
        )
    }

    fn support(&self, claim: &ClaimId, support: &SupportEval) -> String {
        let status = support.status();
        let (label, _) = self.support_label(support);
        let mut steps = String::new();
        let mut step = |key: &str, value: String| {
            let _ = write!(
                steps,
                "<span class=\"k\">{key}</span><span class=\"unit\">{value}</span>"
            );
        };
        match support {
            SupportEval::Checked { evidence, .. } => {
                step(
                    "check",
                    format!(
                        "{} {}",
                        evidence_ref(evidence),
                        self.evidence_brief(evidence)
                    ),
                );
            }
            SupportEval::ViaModel {
                claim: model,
                correspondence,
                evidence,
                ..
            } => {
                let link = self
                    .project
                    .correspondence(correspondence)
                    .expect("validated");
                step(
                    "link",
                    match evidence {
                        Some(evidence) => format!(
                            "{} generated by {} {}",
                            reference("link", correspondence.as_str()),
                            evidence_ref(evidence),
                            self.evidence_brief(evidence)
                        ),
                        None => format!(
                            "{} <span class=\"brief\">{}unlinked</span>",
                            reference("link", correspondence.as_str()),
                            Mark::Gap.html()
                        ),
                    },
                );
                if let CorrespondenceMethod::Open(obligation) = &link.method {
                    step("owes", escape(obligation));
                }
                step("model", self.claim_brief(model));
                for inner in &self.evaluator.claim(model).supports {
                    if let SupportEval::Theorem {
                        evidence,
                        theorem,
                        axioms,
                        ..
                    } = inner
                    {
                        step("theorem", self.theorem_line(evidence, theorem.as_str()));
                        step("axioms", axiom_list(axioms.as_deref()));
                    }
                }
            }
            SupportEval::Theorem {
                evidence,
                theorem,
                axioms,
                ..
            } => {
                step("theorem", self.theorem_line(evidence, theorem.as_str()));
                step("axioms", axiom_list(axioms.as_deref()));
            }
        }
        step(
            "assumes",
            self.assumption_refs(self.evaluator.assumptions(claim, support)),
        );
        format!(
            "<div class=\"support\"><div class=\"support-head\">{}<b>{label}</b> {}</div>\
             <div class=\"steps\">{steps}</div></div>",
            Mark::support(status).html(),
            status.as_str(),
        )
    }

    fn theorem_line(&self, evidence: &EvidenceId, theorem: &str) -> String {
        format!(
            "{} by {} {}",
            code(theorem),
            evidence_ref(evidence),
            self.evidence_brief(evidence)
        )
    }

    fn evidence(&self) -> String {
        let mut rows = String::new();
        let mut count = 0;
        for evidence in self.project.evidence() {
            count += 1;
            rows.push_str(&self.evidence_row(evidence));
        }
        group(
            "evidence",
            "Checks",
            false,
            count,
            &head(
                "c-evidence",
                &["", "check", "checker", "result", "freshness"],
            ),
            &rows,
        )
    }

    fn evidence_row(&self, evidence: &Evidence) -> String {
        let id = &evidence.id;
        let state = self.evaluator.evidence(id);
        let record = self.evaluator.record(id);
        let mark = Mark::evidence(state);
        let configuration = self
            .project
            .configuration(&evidence.configuration)
            .expect("validated");
        let mut tokens = vec![
            mark.token(),
            evidence.check.checker(),
            freshness_token(&state.freshness),
        ];
        if let Some(outcome) = &state.outcome {
            tokens.push(outcome.verdict());
        }
        if !state.applies {
            tokens.push("inapplicable");
        }
        if self.unsettled.contains(id) {
            tokens.push("unsettled");
        }
        let summary = format!(
            "{mark}<span class=\"id\">{name}</span><span>{checker}{width}</span><span>{result}</span><span class=\"state\">{fresh}</span>",
            mark = mark.html(),
            name = escape(id.as_str()),
            checker = evidence.check.checker(),
            width = configuration
                .pointer_width
                .map_or_else(String::new, |width| format!(", {width}")),
            result = self.result_text(id),
            fresh = freshness_text(&state.freshness),
        );
        let artifact_line = |artifact: &Artifact| {
            let recorded = record.and_then(|record| {
                record
                    .inputs
                    .get(artifact)
                    .or_else(|| record.outputs.get(artifact))
            });
            let (origin, file) = match artifact {
                Artifact::Pinned(path) => ("pin", path),
                Artifact::Merci(path) => ("merci", path),
            };
            format!(
                "<span class=\"unit line\"><span class=\"k\">{origin}</span> {} {}</span>",
                code(file.as_str()),
                recorded.map_or_else(String::new, digest)
            )
        };
        let mut items = vec![(
            "configuration",
            format!(
                "{} {}",
                code(configuration.id.as_str()),
                configuration_text(configuration)
            ),
        )];
        items.push(("reads", list(evidence.inputs().iter().map(artifact_line))));
        let outputs = evidence.outputs();
        if !outputs.is_empty() {
            items.push((
                if record.is_some_and(|record| !record.outputs.is_empty()) {
                    "writes"
                } else {
                    "would write"
                },
                list(outputs.iter().map(artifact_line)),
            ));
        }
        if let Check::Lean(lean) = &evidence.check {
            let recorded = match &state.outcome {
                Some(Outcome::Pass { theorems, .. } | Outcome::Open { theorems, .. }) => {
                    Some(theorems)
                }
                _ => None,
            };
            items.push((
                "theorems",
                list(lean.theorems.iter().map(|theorem| {
                    format!(
                        "<span class=\"unit line\">{} <span class=\"k\">axioms</span> {}</span>",
                        code(theorem.as_str()),
                        axiom_list(recorded.and_then(|map| map.get(theorem)).map(Vec::as_slice))
                    )
                })),
            ));
        }
        match &state.outcome {
            Some(Outcome::Fail { diagnostic } | Outcome::Refused { diagnostic }) => {
                items.push((
                    "diagnostic",
                    format!("<pre class=\"diag unit\">{}</pre>", escape(diagnostic)),
                ));
            }
            Some(Outcome::Open {
                sorry, unfinished, ..
            }) => {
                items.push((
                    "sorry",
                    list(sorry.iter().map(|site| {
                        format!(
                            "<span class=\"unit\">{}</span>",
                            code(&format!("{}:{}:{}", site.module, site.line, site.column))
                        )
                    })),
                ));
                if !unfinished.is_empty() {
                    items.push(("unfinished", list(unfinished.iter().map(|name| code(name)))));
                }
            }
            _ => {}
        }
        if let Freshness::Stale(drift) = &state.freshness {
            items.push(("drift", list(drift.iter().map(drift_line))));
        }
        if let Some(record) = record {
            items.push((
                "tools",
                list(record.tools.iter().map(|(tool, version)| {
                    format!(
                        "<span class=\"unit\"><span class=\"k\">{}</span> {}</span>",
                        escape(tool),
                        code(version)
                    )
                })),
            ));
        }
        items.push((
            "assumes",
            self.assumption_refs(evidence.assumes.iter().cloned()),
        ));
        items.push((
            "speaks for",
            list(
                self.users
                    .get(id)
                    .into_iter()
                    .flatten()
                    .map(|claim| self.claim_brief(claim)),
            ),
        ));
        let body = format!(
            "<p class=\"statement unit\">{}</p>{}",
            escape(&evidence.summary),
            facts(&items)
        );
        open_row(
            &anchor("evidence", id.as_str()),
            &tokens.join(" "),
            "c-evidence",
            &summary,
            &body,
        )
    }

    /// Every declared theorem with its mark and row.
    fn theorem_rows(&self) -> Vec<(Mark, String)> {
        let mut out = Vec::new();
        for evidence in self.project.evidence() {
            let Check::Lean(lean) = &evidence.check else {
                continue;
            };
            let state = self.evaluator.evidence(&evidence.id);
            let recorded = match &state.outcome {
                Some(Outcome::Pass { theorems, .. } | Outcome::Open { theorems, .. }) => {
                    Some(theorems)
                }
                _ => None,
            };
            for theorem in &lean.theorems {
                let axioms = recorded.and_then(|map| map.get(theorem));
                let mark = match axioms {
                    _ if !state.applies => Mark::Fails,
                    Some(axioms) if axioms.iter().any(|axiom| axiom == "sorryAx") => Mark::Gap,
                    Some(axioms)
                        if axioms
                            .iter()
                            .any(|axiom| !AXIOM_CEILING.contains(&axiom.as_str())) =>
                    {
                        Mark::Fails
                    }
                    Some(_) if !state.pending() => Mark::Holds,
                    None if !state.pending() => Mark::Fails,
                    _ => Mark::Pending,
                };
                // Only rows of `open_sorry` and `open_declarations` carry
                // `sorry`, so the header's sorry tally counts each once.
                let token = if mark == Mark::Holds { " proved" } else { "" };
                let cells = format!(
                    "{}<span class=\"id\">{}</span>{}<span>{}</span>",
                    mark.html(),
                    escape(theorem.as_str()),
                    evidence_ref(&evidence.id),
                    axiom_list(axioms.map(Vec::as_slice)),
                );
                out.push((
                    mark,
                    plain_row(
                        Some(&format!(
                            "{}-{}",
                            anchor("theorem", evidence.id.as_str()),
                            escape(theorem.as_str())
                        )),
                        &format!("theorem {}{token}", mark.token()),
                        "c-lean",
                        &cells,
                    ),
                ));
            }
        }
        out
    }

    fn lean(&self) -> String {
        let theorems = self.theorem_rows();
        let mut count = theorems.len();
        let mut rows: String = theorems.into_iter().map(|(_, row)| row).collect();
        let status = |current: bool| {
            if current {
                Mark::Gap.html()
            } else {
                Mark::Pending.html()
            }
        };
        for (evidence, site, current) in self.evaluator.open_sorry() {
            count += 1;
            let cells = format!(
                "{}<span class=\"id\">{}</span>{}<span>sorry{}</span>",
                status(current),
                escape(&format!("{}:{}:{}", site.module, site.line, site.column)),
                evidence_ref(&evidence),
                if current { "" } else { ", record stale" },
            );
            rows.push_str(&plain_row(None, "sorry gap", "c-lean", &cells));
        }
        for (evidence, declaration, current) in self.evaluator.open_declarations() {
            count += 1;
            let cells = format!(
                "{}<span class=\"id\">{}</span>{}<span>depends on <code>sorryAx</code>{}</span>",
                status(current),
                escape(&declaration),
                evidence_ref(&evidence),
                if current { "" } else { ", record stale" },
            );
            rows.push_str(&plain_row(None, "sorry gap unfinished", "c-lean", &cells));
        }
        // Written declarations no claim rests on: what pruning starts from.
        // While graphs are missing or stale, say why instead of guessing.
        if let Some(withheld) = &self.withheld {
            count += 1;
            let cells = format!(
                "{}<span class=\"id\">pruning withheld</span><span>{}</span><span>{}</span>",
                Mark::Idle.html(),
                list(
                    withheld
                        .stale
                        .iter()
                        .chain(&withheld.ungraphed)
                        .map(evidence_ref)
                ),
                "graphs missing or stale; rerun these checks",
            );
            rows.push_str(&plain_row(None, "withheld", "c-lean", &cells));
        }
        for item in &self.unreached {
            for declaration in &item.declarations {
                count += 1;
                let cells = format!(
                    "{}<span class=\"id\">{}</span>{}<span>in no claim's recorded proof dependencies{}</span>",
                    Mark::Idle.html(),
                    escape(declaration),
                    code(item.module.as_str()),
                    if item.generated {
                        "; generated, narrow its translation"
                    } else {
                        ""
                    },
                );
                let tokens = if item.generated {
                    "unreached generated"
                } else {
                    "unreached"
                };
                rows.push_str(&plain_row(None, tokens, "c-lean", &cells));
            }
        }
        group(
            "lean",
            "Lean",
            false,
            count,
            &head("c-lean", &["", "declaration", "check", "axioms"]),
            &rows,
        )
    }

    fn links(&self) -> String {
        let mut rows = String::new();
        let mut count = 0;
        for link in self.project.correspondences() {
            count += 1;
            let mark = self.link_mark(&link.method);
            let component = self.project.component(&link.component).expect("validated");
            let model = self.project.model(&link.model).expect("validated");
            let (method, token) = match &link.method {
                CorrespondenceMethod::Generated(evidence) => (
                    format!("generated by {}", evidence_ref(evidence)),
                    "generated",
                ),
                CorrespondenceMethod::Open(_) => ("unlinked".to_owned(), "unlinked"),
            };
            let summary = format!(
                "{}<span class=\"id\">{}</span><span>{}</span><span>{}</span><span>{method}</span>",
                mark.html(),
                escape(link.id.as_str()),
                code(component.item.as_str()),
                code(model.declaration.as_str()),
            );
            let mut items = Vec::new();
            match &link.method {
                CorrespondenceMethod::Generated(evidence) => items.push((
                    "check",
                    format!(
                        "{} {}",
                        evidence_ref(evidence),
                        self.evidence_brief(evidence)
                    ),
                )),
                CorrespondenceMethod::Open(obligation) => {
                    items.push((
                        "owes",
                        format!("<span class=\"unit\">{}</span>", escape(obligation)),
                    ));
                }
            }
            items.push((
                "model",
                format!(
                    "{} in {}",
                    reference("model", link.model.as_str()),
                    code(model.module.as_str())
                ),
            ));
            items.push((
                "assumes",
                self.assumption_refs(link.assumes.iter().cloned()),
            ));
            items.push((
                "carries",
                list(
                    self.links
                        .get(&link.id)
                        .into_iter()
                        .flatten()
                        .map(|claim| self.claim_brief(claim)),
                ),
            ));
            rows.push_str(&open_row(
                &anchor("link", link.id.as_str()),
                &format!("{} {token}", mark.token()),
                "c-link",
                &summary,
                &facts(&items),
            ));
        }
        group(
            "links",
            "Links",
            false,
            count,
            &head("c-link", &["", "link", "code", "model", "method"]),
            &rows,
        )
    }

    fn pin(&self) -> String {
        let mut rows = String::new();
        for (path, sha, impact) in &self.files {
            let mut parts = Vec::new();
            if !impact.rerun.is_empty() {
                parts.push(format!(
                    "<span class=\"k\">reruns</span> {}",
                    list(impact.rerun.iter().map(evidence_ref))
                ));
            }
            if !impact.pending.is_empty() {
                parts.push(format!(
                    "<span class=\"k\">may rerun</span> {}",
                    list(impact.pending.iter().map(evidence_ref))
                ));
            }
            if !impact.claims.is_empty() {
                parts.push(format!(
                    "<span class=\"k\">drops</span> {}",
                    list(impact.claims.iter().map(|(id, _, after)| {
                        format!(
                            "{} <span class=\"brief\">{}{}</span>",
                            claim_ref(id),
                            Mark::claim(*after).html(),
                            after.as_str()
                        )
                    }))
                ));
            }
            let defines: Vec<String> = self
                .project
                .components()
                .filter(|component| component.file.as_ref() == Some(*path))
                .map(|component| reference("component", component.id.as_str()))
                .collect();
            let token = if !impact.rerun.is_empty() {
                "reruns"
            } else if !impact.software_only.is_empty() {
                parts.push(format!(
                    "<span class=\"k\">software edges of</span> {}",
                    list(defines)
                ));
                "software"
            } else {
                parts.push("<span class=\"none\">nothing</span>".into());
                "unread"
            };
            let cells = format!(
                "<span class=\"id\">{}</span>{}<span class=\"change\">{}</span>",
                escape(path.as_str()),
                digest(sha),
                parts.join(" ")
            );
            rows.push_str(&plain_row(None, &format!("file {token}"), "c-pin", &cells));
        }
        group(
            "pin",
            &format!(
                "Pinned files <code class=\"hash\">{}</code>",
                escape(self.project.pin.revision.short())
            ),
            false,
            self.files.len(),
            &head("c-pin", &["file", "sha256", "if it changes"]),
            &rows,
        )
    }

    fn movement(&self) -> String {
        let Some((revision, impact)) = self.moved else {
            return String::new();
        };
        let ids = |items: &[EvidenceId]| list(items.iter().map(evidence_ref));
        let items = vec![
            (
                "changed",
                list(impact.changed.iter().map(|(path, before, after)| {
                    format!(
                        "<span class=\"unit line\">{} {} <span class=\"k\">to</span> {}</span>",
                        code(path.as_str()),
                        maybe_digest(before.as_ref()),
                        maybe_digest(after.as_ref())
                    )
                })),
            ),
            ("reruns", ids(&impact.rerun)),
            ("may rerun", ids(&impact.pending)),
            (
                "drops",
                list(impact.claims.iter().map(|(id, _, after)| {
                    format!(
                        "{} <span class=\"brief\">{}{}</span>",
                        claim_ref(id),
                        Mark::claim(*after).html(),
                        after.as_str()
                    )
                })),
            ),
            (
                "exposes",
                list(
                    impact
                        .components
                        .iter()
                        .map(|id| reference("component", id.as_str())),
                ),
            ),
            (
                "software only",
                list(impact.software_only.iter().map(|path| code(path.as_str()))),
            ),
            (
                "untracked",
                list(impact.untracked.iter().map(|path| code(path.as_str()))),
            ),
        ];
        let token = if impact.rerun.is_empty() {
            "move"
        } else {
            "move rerun"
        };
        let row = format!(
            "<div class=\"row plain unit\" data-is=\"{token}\">{}</div>",
            facts(&items)
        );
        group(
            "move",
            &format!(
                "Move to <code class=\"hash\">{}</code>",
                escape(revision.short())
            ),
            true,
            1,
            "",
            &row,
        )
    }

    fn components(&self) -> String {
        let mut rows = String::new();
        let mut count = 0;
        for component in self.project.components() {
            count += 1;
            let relied = self.evaluator.relied_on(&component.id);
            let cells = format!(
                "<span class=\"kw\">{kw}</span><span class=\"id\">{id}</span><span>{item}{file}</span><span>{uses}</span><span>{relies}</span>",
                kw = component_keyword(component.kind),
                id = escape(component.id.as_str()),
                item = code(component.item.as_str()),
                file = component
                    .file
                    .as_ref()
                    .map_or_else(String::new, |file| format!(
                        " <span class=\"k\">in</span> {}",
                        code(file.as_str())
                    )),
                uses = list(
                    component
                        .uses
                        .iter()
                        .map(|id| reference("component", id.as_str()))
                ),
                relies = list(relied.iter().map(|id| self.claim_brief(id))),
            );
            rows.push_str(&plain_row(
                Some(&anchor("component", component.id.as_str())),
                &format!("component {}", component.kind.as_str()),
                "c-comp",
                &cells,
            ));
        }
        group(
            "components",
            "Components",
            false,
            count,
            &head(
                "c-comp",
                &[
                    "",
                    "component",
                    "item",
                    "uses (software)",
                    "relies on (proof)",
                ],
            ),
            &rows,
        )
    }

    fn models(&self) -> String {
        let mut rows = String::new();
        let mut count = 0;
        for model in self.project.models() {
            count += 1;
            let about = self.project.claims().filter(|claim| {
                matches!(&claim.subject, Subject::Model { model: id, .. } if *id == model.id)
            });
            let cells = format!(
                "<span class=\"id\">{}</span>{}{}<span>{}</span>",
                escape(model.id.as_str()),
                code(model.declaration.as_str()),
                code(model.module.as_str()),
                list(about.map(|claim| self.claim_brief(&claim.id))),
            );
            rows.push_str(&plain_row(
                Some(&anchor("model", model.id.as_str())),
                "model",
                "c-model",
                &cells,
            ));
        }
        group(
            "models",
            "Models",
            false,
            count,
            &head("c-model", &["model", "declaration", "module", "claims"]),
            &rows,
        )
    }

    fn assumptions(&self) -> String {
        let mut rows = String::new();
        let mut count = 0;
        for assumption in self.project.assumptions() {
            count += 1;
            let cells = format!(
                "<span class=\"kw\">{}</span><span class=\"id\">{}</span><span>{}</span><span>{}</span>",
                assumption.kind.as_str(),
                escape(assumption.id.as_str()),
                escape(&assumption.statement),
                list(
                    self.assumed_by
                        .get(&assumption.id)
                        .into_iter()
                        .flatten()
                        .map(claim_ref)
                ),
            );
            rows.push_str(&plain_row(
                Some(&anchor("assumption", assumption.id.as_str())),
                &format!("assumption {}", assumption.kind.as_str()),
                "c-asm",
                &cells,
            ));
        }
        group(
            "assumptions",
            "Assumptions",
            false,
            count,
            &head("c-asm", &["kind", "assumption", "premise", "claims"]),
            &rows,
        )
    }

    fn configurations(&self) -> String {
        let mut rows = String::new();
        let mut count = 0;
        for configuration in self.project.configurations() {
            count += 1;
            let cells = format!(
                "<span class=\"id\">{}</span><span>{}</span>",
                escape(configuration.id.as_str()),
                configuration_text(configuration),
            );
            rows.push_str(&plain_row(
                Some(&anchor("config", configuration.id.as_str())),
                "configuration",
                "c-conf",
                &cells,
            ));
        }
        group(
            "configurations",
            "Configurations",
            false,
            count,
            &head("c-conf", &["configuration", "tools and target"]),
            &rows,
        )
    }

    /// The same evaluation for machines, with keys in byte order so the
    /// bytes do not depend on serde_json's features in the build.
    fn json(&self) -> String {
        use serde_json::{Value, json};
        let evaluator = self.evaluator;
        let project = self.project;
        let ids = |items: &[EvidenceId]| -> Vec<String> {
            items.iter().map(|id| id.as_str().to_owned()).collect()
        };
        let claims: Vec<Value> = project
            .claims()
            .map(|claim| {
                let eval = evaluator.claim(&claim.id);
                let supports: Vec<Value> = eval
                    .supports
                    .iter()
                    .map(|support| {
                        let assumes: Vec<String> = evaluator
                            .assumptions(&claim.id, support)
                            .into_iter()
                            .map(|id| id.as_str().to_owned())
                            .collect();
                        let status = support.status().as_str();
                        match support {
                            SupportEval::Checked { evidence, .. } => json!({
                                "kind": "checked", "status": status,
                                "evidence": evidence.as_str(), "assumes": assumes,
                            }),
                            SupportEval::ViaModel {
                                claim: model,
                                correspondence,
                                evidence,
                                ..
                            } => json!({
                                "kind": "via-model", "status": status,
                                "claim": model.as_str(),
                                "correspondence": correspondence.as_str(),
                                "evidence": evidence.as_ref().map(EvidenceId::as_str),
                                "assumes": assumes,
                            }),
                            SupportEval::Theorem {
                                evidence,
                                theorem,
                                axioms,
                                ..
                            } => json!({
                                "kind": "theorem", "status": status,
                                "evidence": evidence.as_str(), "theorem": theorem.as_str(),
                                "axioms": axioms, "assumes": assumes,
                            }),
                        }
                    })
                    .collect();
                let subject = match &claim.subject {
                    Subject::Implementation { component, .. } => {
                        json!({ "component": component.as_str() })
                    }
                    Subject::Model { model, .. } => json!({ "model": model.as_str() }),
                };
                json!({
                    "id": claim.id.as_str(),
                    "status": status_token(eval.status),
                    "subject": subject,
                    "statement": claim.statement,
                    // Declared on the claim, so present with no support;
                    // each support adds its own below.
                    "assumes": claim.assumes.iter().map(AssumptionId::as_str).collect::<Vec<_>>(),
                    "supports": supports,
                    "premises": eval.premises.iter().map(|(id, status)| json!({
                        "claim": id.as_str(), "status": status_token(*status),
                    })).collect::<Vec<_>>(),
                })
            })
            .collect();
        let evidence: Vec<Value> = project
            .evidence()
            .map(|evidence| {
                let state = evaluator.evidence(&evidence.id);
                json!({
                    "id": evidence.id.as_str(),
                    "checker": evidence.check.checker(),
                    "configuration": evidence.configuration.as_str(),
                    "applies": state.applies,
                    "freshness": freshness_token(&state.freshness),
                    "verdict": state.outcome.as_ref().map(Outcome::verdict),
                    "inputs": evidence.inputs().iter().map(ToString::to_string).collect::<Vec<_>>(),
                    "outputs": evidence.outputs().iter().map(ToString::to_string).collect::<Vec<_>>(),
                })
            })
            .collect();
        let files: Vec<Value> = self
            .files
            .iter()
            .map(|(path, sha, impact)| {
                json!({
                    "path": path.as_str(),
                    "sha256": sha.to_string(),
                    "rerun": ids(&impact.rerun),
                    "pending": ids(&impact.pending),
                })
            })
            .collect();
        let components: Vec<Value> = project
            .components()
            .map(|component| {
                json!({
                    "id": component.id.as_str(),
                    "kind": component.kind.as_str(),
                    "item": component.item.as_str(),
                    "uses": component.uses.iter().map(ComponentId::as_str).collect::<Vec<_>>(),
                    "relies": evaluator.relied_on(&component.id).iter().map(|id| id.as_str().to_owned()).collect::<Vec<_>>(),
                })
            })
            .collect();
        let sorry: Vec<Value> = evaluator
            .open_sorry()
            .into_iter()
            .map(|(evidence, site, current)| {
                json!({
                    "evidence": evidence.as_str(), "module": site.module.as_str(),
                    "line": site.line, "column": site.column, "current": current,
                })
            })
            .chain(evaluator.open_declarations().into_iter().map(
                |(evidence, declaration, current)| {
                    json!({
                        "evidence": evidence.as_str(), "declaration": declaration, "current": current,
                    })
                },
            ))
            .collect();
        let moved = self.moved.map(|(revision, impact)| {
            json!({
                "revision": revision.as_str(),
                "changed": impact.changed.iter().map(|(path, ..)| path.as_str()).collect::<Vec<_>>(),
                "rerun": ids(&impact.rerun),
                "pending": ids(&impact.pending),
                "claims": impact.claims.iter().map(|(id, before, after)| json!({
                    "claim": id.as_str(), "before": status_token(*before), "after": status_token(*after),
                })).collect::<Vec<_>>(),
            })
        });
        let value = json!({
            "schema": STATUS_SCHEMA,
            "project": project.id.as_str(),
            "origin": project.pin.origin,
            "revision": project.pin.revision.as_str(),
            "claims": claims,
            "evidence": evidence,
            "sorry": sorry,
            "unsettled": self.unsettled.iter().map(EvidenceId::as_str).collect::<Vec<_>>(),
            "files": files,
            "components": components,
            "move": moved,
            "cones": self.cones.iter().map(|(claim, cone)| (claim.as_str().to_owned(), json!({
                "declarations": cone.declarations.len(),
                "modules": cone.modules.iter().map(LeanModule::as_str).collect::<Vec<_>>(),
                "ungraphed": cone.ungraphed.iter().map(EvidenceId::as_str).collect::<Vec<_>>(),
                "stale": cone.stale.iter().map(EvidenceId::as_str).collect::<Vec<_>>(),
            }))).collect::<serde_json::Map<String, Value>>(),
            "pruning_withheld": self.withheld.as_ref().map(|withheld| json!({
                "stale": withheld.stale.iter().map(EvidenceId::as_str).collect::<Vec<_>>(),
                "ungraphed": withheld.ungraphed.iter().map(EvidenceId::as_str).collect::<Vec<_>>(),
            })),
            "unreached": self.unreached.iter().map(|item| json!({
                "module": item.module.as_str(),
                "generated": item.generated,
                "declarations": item.declarations,
                "mentioned": item.mentioned,
                "auxiliary": item.auxiliary.len(),
            })).collect::<Vec<_>>(),
            "blockers": Less::new(evaluator).blockers().iter().map(|blocker| json!({
                "declaration": blocker.declaration,
                "evidence": blocker.evidence.as_str(),
                "current": blocker.current,
                "claims": blocker.claims.iter().map(ClaimId::as_str).collect::<Vec<_>>(),
                "certain": blocker.certain,
            })).collect::<Vec<_>>(),
        });
        let mut out = String::new();
        wills::write_canonical(&value, &mut out);
        out.push('\n');
        out
    }
}

fn axiom_list(axioms: Option<&[String]>) -> String {
    match axioms {
        None => "<span class=\"none\">not recorded</span>".into(),
        Some([]) => "<span class=\"none\">none</span>".into(),
        Some(axioms) => list(axioms.iter().map(|axiom| {
            if AXIOM_CEILING.contains(&axiom.as_str()) {
                code(axiom)
            } else {
                format!("<code class=\"foreign\">{}</code>", escape(axiom))
            }
        })),
    }
}

fn drift_line(drift: &Drift) -> String {
    let body = match drift {
        Drift::Definition => "definition or configuration changed".into(),
        Drift::Input {
            artifact,
            recorded,
            current,
        } => format!(
            "reads {} {} <span class=\"k\">now</span> {}",
            code(&artifact.to_string()),
            maybe_digest(recorded.as_ref()),
            maybe_digest(current.as_ref())
        ),
        Drift::Output {
            artifact,
            recorded,
            current,
        } => format!(
            "wrote {} {} <span class=\"k\">now</span> {}",
            code(&artifact.to_string()),
            maybe_digest(recorded.as_ref()),
            maybe_digest(current.as_ref())
        ),
        Drift::Upstream { evidence, artifact } => format!(
            "waits on {} for {}",
            evidence_ref(evidence),
            code(&artifact.to_string())
        ),
    };
    format!("<span class=\"unit line\">{body}</span>")
}

fn changed_pin(pin: &Pin, path: &RelPath) -> Pin {
    let mut next = pin.clone();
    let digest = next.files.get(path).map_or_else(
        || Sha256::of(b"added"),
        |old| Sha256::of(old.to_string().as_bytes()),
    );
    next.files.insert(path.clone(), digest);
    next
}

/// A rendered page read back: its header tallies and the tokens of each
/// group's rows, so tests can hold the header to the rows it counts.
#[cfg(test)]
pub(crate) mod probe {
    use std::collections::{BTreeMap, BTreeSet};

    /// One header tally.
    #[derive(Debug)]
    pub struct Tally {
        pub group: Option<String>,
        pub token: Option<String>,
        pub count: usize,
        pub attention: bool,
        pub mark: String,
    }

    fn attribute(tag: &str, name: &str) -> Option<String> {
        let key = format!(" {name}=\"");
        let start = tag.find(&key)? + key.len();
        let end = tag[start..].find('"')? + start;
        Some(tag[start..end].to_owned())
    }

    fn between<'t>(text: &'t str, open: &str, close: &str) -> &'t str {
        let start = text.find(open).expect("opening text") + open.len();
        let end = text[start..].find(close).expect("closing text") + start;
        &text[start..end]
    }

    pub fn tallies(page: &str) -> Vec<Tally> {
        page.match_indices("<a class=\"tally")
            .map(|(at, _)| {
                let anchor = &page[at..at + page[at..].find("</a>").expect("closed tally")];
                let tag = &anchor[..anchor.find('>').expect("tag")];
                Tally {
                    group: attribute(tag, "data-in"),
                    token: attribute(tag, "data-is"),
                    count: between(anchor, "<b>", "</b>").parse().expect("a count"),
                    attention: tag.contains("attention"),
                    mark: between(anchor, "class=\"mark ", "\"").to_owned(),
                }
            })
            .collect()
    }

    pub fn rows(page: &str) -> BTreeMap<String, Vec<BTreeSet<String>>> {
        let mut out = BTreeMap::new();
        for part in page.split("<details class=\"group\" id=\"").skip(1) {
            let id = part[..part.find('"').expect("group id")].to_owned();
            let rows = part
                .match_indices("class=\"row")
                .filter(|(at, key)| !part[at + key.len()..].starts_with('s'))
                .map(|(at, _)| {
                    let tag = &part[at..at + part[at..].find('>').expect("row tag")];
                    attribute(tag, "data-is")
                        .expect("every row has tokens")
                        .split(' ')
                        .filter(|token| !token.is_empty())
                        .map(str::to_owned)
                        .collect()
                })
                .collect();
            out.insert(id, rows);
        }
        out
    }

    /// Every tally that filters counts exactly the rows its filter shows.
    pub fn assert_consistent(page: &str) {
        let rows = rows(page);
        for tally in tallies(page) {
            let (Some(group), Some(token)) = (&tally.group, &tally.token) else {
                continue;
            };
            let counted = rows
                .get(group)
                .unwrap_or_else(|| panic!("tally for missing group {group}"))
                .iter()
                .filter(|tokens| tokens.contains(token))
                .count();
            assert_eq!(counted, tally.count, "in:{group} is:{token}");
        }
    }
}

#[cfg(test)]
mod tests;
