use std::collections::BTreeMap;

use proptest::prelude::*;
use wills::fixture::{MANIFEST, THEOREM, all_pass, observed, pass, pin, project, records};
use wills::{Declaration, LeanName, Record, SorrySite, Target};

use super::*;
use crate::probe;

fn id(text: &str) -> EvidenceId {
    EvidenceId::new(text).unwrap()
}

proptest! {
    #[test]
    fn escaped_text_cannot_open_markup(text in "\\PC{0,64}") {
        let escaped = escape(&text);
        prop_assert!(!escaped.contains(['<', '>', '"', '\'']));
        prop_assert_eq!(
            escaped.replace("&lt;", "<").replace("&gt;", ">").replace("&quot;", "\"").replace("&#39;", "'").replace("&amp;", "&"),
            text
        );
    }
}

#[test]
fn the_site_never_vouches_for_an_open_or_unsettled_proof() {
    let project = project();
    let observed = observed(&project);
    let page = |records: &BTreeMap<EvidenceId, Record>| {
        let evaluator = Evaluator::new(&project, records, &observed, Target::default());
        let pages = [Page {
            evaluator: &evaluator,
            moved: None,
        }];
        render(&pages)
            .into_iter()
            .find(|(path, _)| path.as_str() == "demo/index.html")
            .unwrap()
            .1
    };
    let sorry = |page: &str| {
        probe::tallies(page)
            .into_iter()
            .find(|tally| tally.token.as_deref() == Some("sorry"))
            .expect("the header always counts sorry")
    };
    let unsettled = |page: &str| {
        probe::tallies(page)
            .iter()
            .any(|tally| tally.token.as_deref() == Some("unsettled"))
    };
    // `sorryAx` recorded without a source position.
    let open = Outcome::Open {
        theorems: BTreeMap::from([(LeanName::new(THEOREM).unwrap(), vec!["sorryAx".into()])]),
        sorry: Vec::new(),
        unfinished: Vec::new(),
    };
    let shown = page(&records(&project, &observed, &[("add-lean", open)]));
    assert!(shown.contains("depends on <code>sorryAx</code>"), "{shown}");
    let tally = sorry(&shown);
    assert!(tally.count == 1 && tally.attention && tally.mark == "m-gap");
    // No Lean record: zero sorry found, but not vouched for.
    let missing = page(&records(&project, &observed, &[]));
    let tally = sorry(&missing);
    assert!(tally.count == 0 && tally.attention && tally.mark == "m-pending");
    assert!(unsettled(&missing));
    let settled = page(&all_pass(&project, &observed));
    let tally = sorry(&settled);
    assert!(tally.count == 0 && !tally.attention && tally.mark == "m-holds");
    assert!(!unsettled(&settled));
}

#[test]
fn a_private_project_never_reaches_the_static_site() {
    let render = |manifest: &str| {
        let project = Project::new(manifest, pin()).unwrap();
        let observed = observed(&project);
        let records = all_pass(&project, &observed);
        let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
        render(&[Page {
            evaluator: &evaluator,
            moved: None,
        }])
    };
    let manifest = MANIFEST;
    let public = render(manifest);
    let page = &public
        .iter()
        .find(|(path, _)| path.as_str() == "demo/index.html")
        .unwrap()
        .1;
    assert!(page.contains(&format!(
        "<a class=\"project\" href=\"https://marcellus.example/p/demo?rev={}\"",
        pin().revision
    )));
    let private = render(&manifest.replacen("visibility = \"public\"\n", "", 1));
    let paths: Vec<&str> = private.iter().map(|(path, _)| path.as_str()).collect();
    assert_eq!(paths, ["style.css", "merci.js", "index.html"]);
    assert!(
        private
            .iter()
            .all(|(_, contents)| !contents.contains("demo") && !contents.contains("Demo")),
        "nothing of a private project is rendered"
    );

    // Published into the same directory, a project that turns private
    // leaves nothing behind.
    let out = std::env::temp_dir().join(format!("merci-private-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&out);
    assert!(wills::publish_site(&out, &public).unwrap().is_empty());
    assert!(out.join("demo/status.json").is_file());
    let removed = wills::publish_site(&out, &private).unwrap();
    let removed: Vec<&str> = removed.iter().map(RelPath::as_str).collect();
    assert_eq!(removed, ["demo/index.html", "demo/status.json"]);
    let left = std::fs::read_dir(&out)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .collect::<std::collections::BTreeSet<_>>();
    std::fs::remove_dir_all(&out).unwrap();
    assert_eq!(
        left,
        [".merci-site", "index.html", "merci.js", "style.css"]
            .map(String::from)
            .into()
    );
}

#[test]
fn status_json_keeps_the_assumptions_of_a_claim_without_support() {
    let manifest = format!(
        "{}\n[[claim]]\nid = \"BARE\"\ncomponent = \"add\"\nstatement = \"Unchecked.\"\nassumes = [\"kani-sound\"]\n",
        MANIFEST
    );
    let project = Project::new(&manifest, pin()).unwrap();
    let observed = observed(&project);
    let records = all_pass(&project, &observed);
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let pages = [Page {
        evaluator: &evaluator,
        moved: None,
    }];
    let status = render(&pages)
        .into_iter()
        .find(|(path, _)| path.as_str() == "demo/status.json")
        .unwrap()
        .1;
    let status: serde_json::Value = serde_json::from_str(&status).unwrap();
    let bare = status["claims"]
        .as_array()
        .unwrap()
        .iter()
        .find(|claim| claim["id"] == "BARE")
        .unwrap();
    assert_eq!(bare["supports"], serde_json::json!([]));
    assert_eq!(bare["assumes"], serde_json::json!(["kani-sound"]));
}

#[test]
fn every_filtering_tally_counts_the_rows_it_shows() {
    let project = project();
    let observed = observed(&project);
    let open = Outcome::Open {
        theorems: BTreeMap::from([(LeanName::new(THEOREM).unwrap(), vec!["sorryAx".into()])]),
        sorry: vec![SorrySite {
            module: LeanModule::new("Demo.Budget.Proofs").unwrap(),
            line: 3,
            column: 2,
        }],
        unfinished: vec!["Demo.helper".into()],
    };
    let refused = Outcome::Refused {
        diagnostic: "unsupported".into(),
    };
    let cases = [
        all_pass(&project, &observed),
        records(&project, &observed, &[]),
        records(
            &project,
            &observed,
            &[("add-lean", open), ("add-translation", refused)],
        ),
        records(
            &project,
            &observed,
            &[("add-kani", pass(&project, "add-kani"))],
        ),
        // A recorded graph with declarations no claim rests on.
        {
            let mut graphed = all_pass(&project, &observed);
            let node = |name: &str, uses: &[&str]| Declaration {
                name: name.into(),
                module: LeanModule::new("Demo.Budget.Proofs").unwrap(),
                uses: uses.iter().map(|used| (*used).into()).collect(),
                reaches: Vec::new(),
                derived: false,
                mentioned: false,
            };
            graphed.get_mut(&id("add-lean")).unwrap().graph = Some(vec![
                node("Demo.add_spec", &["Demo.lemma"]),
                node("Demo.lemma", &[]),
                node("Demo.spare", &[]),
                node("Demo.spare.match_1", &[]),
                node("Demo.unused", &["Demo.spare"]),
            ]);
            graphed
        },
    ];
    for records in &cases {
        let evaluator = Evaluator::new(&project, records, &observed, Target::default());
        let pages = [Page {
            evaluator: &evaluator,
            moved: Some((pin().revision, evaluator.impact(&pin()))),
        }];
        for (path, contents) in render(&pages) {
            if path.as_str().ends_with(".html") {
                probe::assert_consistent(&contents);
            }
        }
    }
}

#[test]
fn a_move_that_changes_no_file_still_shows_stale_checks() {
    let project = project();
    let observed = observed(&project);
    let records = records(
        &project,
        &observed,
        &[("add-kani", pass(&project, "add-kani"))],
    );
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let impact = evaluator.impact(&pin());
    assert!(impact.changed.is_empty() && !impact.rerun.is_empty());
    let pages = [Page {
        evaluator: &evaluator,
        moved: Some((pin().revision, impact)),
    }];
    let page = render(&pages)
        .into_iter()
        .find(|(path, _)| path.as_str() == "demo/index.html")
        .unwrap()
        .1;
    assert!(page.contains("<dt>changed</dt><dd><span class=\"none\">none</span></dd>"));
    let reruns = page
        .split("<dt>reruns</dt><dd>")
        .nth(1)
        .and_then(|rest| rest.split("</dd>").next())
        .expect("the move lists what reruns");
    assert!(
        reruns.contains("#evidence-add-lean"),
        "missing records must still be shown: {reruns}"
    );
    let tally = probe::tallies(&page)
        .into_iter()
        .find(|tally| tally.group.is_none())
        .expect("a move tally");
    assert!(tally.count > 0 && tally.attention);
}

#[test]
fn the_page_shows_what_claims_rest_on_and_what_nothing_does() {
    let project = project();
    let observed = observed(&project);
    let mut records = all_pass(&project, &observed);
    let node = |name: &str, uses: &[&str]| Declaration {
        name: name.into(),
        module: LeanModule::new("Demo.Budget.Proofs").unwrap(),
        uses: uses.iter().map(|used| (*used).into()).collect(),
        reaches: Vec::new(),
        derived: false,
        mentioned: false,
    };
    records.get_mut(&id("add-lean")).unwrap().graph = Some(vec![
        node("Demo.add_spec", &["Demo.lemma"]),
        node("Demo.lemma", &[]),
        node("Demo.spare", &[]),
    ]);
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let files = render(&[Page {
        evaluator: &evaluator,
        moved: None,
    }]);
    let page = &files
        .iter()
        .find(|(path, _)| path.as_str() == "demo/index.html")
        .unwrap()
        .1;
    assert!(page.contains("<dt>rests on</dt><dd>2 declarations in"));
    assert!(page.contains("<span class=\"id\">Demo.spare</span>"));
    let tally = probe::tallies(page)
        .into_iter()
        .find(|tally| tally.token.as_deref() == Some("unreached"))
        .expect("an unreached tally");
    assert!(tally.count == 1 && !tally.attention && tally.mark == "m-idle");
    let status = &files
        .iter()
        .find(|(path, _)| path.as_str() == "demo/status.json")
        .unwrap()
        .1;
    let status: serde_json::Value = serde_json::from_str(status).unwrap();
    assert_eq!(status["cones"]["ADD-MODEL"]["declarations"], 2);
    assert_eq!(
        status["unreached"][0]["declarations"],
        serde_json::json!(["Demo.spare"])
    );
}

#[test]
fn static_site_has_zero_third_party_cdns_and_preserves_archival_theme_tokens() {
    let project = project();
    let observed = observed(&project);
    let records = all_pass(&project, &observed);
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let files = render(&[Page {
        evaluator: &evaluator,
        moved: None,
    }]);

    let html = &files
        .iter()
        .find(|(path, _)| path.as_str() == "index.html")
        .unwrap()
        .1;
    assert!(!html.contains("fonts.googleapis.com"));
    assert!(!html.contains("fonts.gstatic.com"));
    assert!(!html.contains("lupum.io"));
    assert!(html.contains("<meta name=\"theme-color\" content=\"#f4f1e9\">"));
    assert!(html.contains("localStorage.getItem('lupum.theme')"));
    assert!(html.contains("id=\"theme-toggle\""));

    let css = &files
        .iter()
        .find(|(path, _)| path.as_str() == "style.css")
        .unwrap()
        .1;
    for token in [
        "#f4f1e9",
        "#202724",
        "#355f60",
        "#ad6b3e",
        "#8d5127",
        "#121619",
        "#5da3a5",
        "#d28b58",
        "font-synthesis: none",
        "tabular-nums",
        "forced-colors: active",
        "prefers-reduced-motion: reduce",
    ] {
        assert!(css.contains(token), "style.css missing {token}");
    }
    for forbidden in [
        "fonts.googleapis.com",
        "Georgia",
        "Helvetica Neue",
        "Menlo",
        "Consolas",
        "SFMono-Regular",
        "Palatino",
        "Segoe UI",
        "local(",
    ] {
        assert!(
            !css.contains(forbidden),
            "style.css must not contain {forbidden}"
        );
    }

    let js = &files
        .iter()
        .find(|(path, _)| path.as_str() == "merci.js")
        .unwrap()
        .1;
    for sink in [
        "innerHTML",
        "outerHTML",
        "eval(",
        "new Function",
        "document.write",
    ] {
        assert!(!js.contains(sink), "merci.js must not contain {sink}");
    }
    assert!(!js.contains("lupum.io"));
}
