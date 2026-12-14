//! merci.dev as rendered from the committed Merci tree: the chain from pin to
//! checker, the open `sorry`, the stale set, and a `status.json` whose bytes
//! the page names. `wills`'s own tests keep the tree current.

use std::path::{Path, PathBuf};

use wills::{Evaluator, Target, Workspace};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

fn workspace() -> Workspace {
    Workspace::open(root()).expect("the Merci root opens")
}

#[test]
fn the_site_shows_the_chain_the_sorry_and_the_stale_set() {
    let workspace = workspace();
    let loaded: Vec<_> = workspace
        .projects()
        .unwrap()
        .iter()
        .map(|id| workspace.load(id).unwrap())
        .collect();
    let evaluators: Vec<_> = loaded
        .iter()
        .map(|item| {
            Evaluator::new(
                &item.project,
                &item.records,
                &item.observed,
                Target::default(),
            )
        })
        .collect();
    let pages: Vec<_> = evaluators
        .iter()
        .map(|evaluator| merci_ui::Page {
            evaluator,
            moved: None,
        })
        .collect();
    let files = merci_ui::render(&pages);
    let page = &files
        .iter()
        .find(|(path, _)| path.as_str() == "marcellus/index.html")
        .expect("a Marcellus page")
        .1;
    let marcellus = loaded
        .iter()
        .position(|item| item.project.id.as_str() == "marcellus")
        .unwrap();
    let pin = &loaded[marcellus].project.pin;
    let tally = |group: &str, token: &str, count: usize| {
        format!(
            "href=\"#{group}\" data-in=\"{group}\" data-is=\"{token}\" data-one=\"{one}\" data-many=\"{many}\"><span class=\"mark m-{mark}\" aria-hidden=\"true\"></span><b>{count}</b>",
            one = if group == "lean" {
                "sorry"
            } else {
                &group[..group.len() - 1]
            },
            many = if group == "lean" { "sorry" } else { group },
            mark = match token {
                "model-only" => "partial",
                "unsupported" | "refused" => "fails",
                _ => "holds",
            },
        )
    };
    let reruns = |evidence: &[&str]| -> String {
        evidence
            .iter()
            .map(|id| format!("<a class=\"ref\" href=\"#evidence-{id}\"><code>{id}</code></a>"))
            .collect()
    };
    for needle in [
        format!("data-full=\"{}\"", pin.revision),
        // The name opens the project's Marcellus workspace at the pin.
        format!(
            "<a class=\"project\" href=\"https://marcellus.cloud/p/marcellus?rev={}\"",
            pin.revision
        ),
        "<main data-project=\"marcellus\" data-status-sha256=\"".into(),
        // The header: what needs attention, then what holds.
        tally("claims", "model-only", 1),
        tally("claims", "unsupported", 1),
        tally("claims", "supported", 3),
        "<b>1</b> <span class=\"noun\">check</span> refused".into(),
        tally("lean", "sorry", 0),
        "<b>0</b> <span class=\"noun\">checks</span> stale".into(),
        // The chain, down to the checker's words.
        "<code>Merci.Marcellus.Budget.add_bounded_transactional</code> by".into(),
        "pass, 24 checks".into(),
        "Returns inside of nested loops are not supported yet".into(),
        "<code>Merci.Correspondence.audit_iff</code> by".into(),
        "<b>unlinked model</b> model only".into(),
        // What a change to each pinned file reruns.
        format!(
            "<span class=\"id\">src/correspondence/budget.rs</span>{}",
            "<code class=\"hash\""
        ),
        format!(
            "<span class=\"k\">reruns</span> <span class=\"list\">{}</span> <span class=\"k\">may rerun</span> <span class=\"list\">{}</span>",
            reruns(&["audit-translation", "budget-kani", "budget-translation"]),
            reruns(&["budget-lean"])
        ),
        "<span class=\"k\">software edges of</span> <span class=\"list\"><a class=\"ref\" href=\"#component-reconcile\">".into(),
    ] {
        assert!(page.contains(&needle), "the page lacks {needle:?}");
    }
    let status = &files
        .iter()
        .find(|(path, _)| path.as_str() == "marcellus/status.json")
        .expect("a Marcellus status.json")
        .1;
    // The page records only the status document it was built with.
    assert!(page.contains(&format!(
        "data-status-sha256=\"{}\"",
        wills::Sha256::of(status.as_bytes())
    )));
    let status: serde_json::Value = serde_json::from_str(status).expect("status.json parses");
    assert_eq!(status["schema"], merci_ui::STATUS_SCHEMA);
    assert_eq!(status["revision"], pin.revision.as_str());
    for claim in loaded[marcellus].project.claims() {
        let shown = status["claims"]
            .as_array()
            .unwrap()
            .iter()
            .find(|item| item["id"] == claim.id.as_str())
            .expect("every claim is listed");
        let status = evaluators[marcellus]
            .claim(&claim.id)
            .status
            .as_str()
            .replace(' ', "-");
        assert_eq!(shown["status"], status.as_str(), "{}", claim.id);
    }
    assert_eq!(
        merci_ui::render(&pages),
        files,
        "rendering is deterministic"
    );
}
