//! An installed command must use the caller's evidence root.

use std::{fs, path::Path, process::Command};

#[test]
fn validate_uses_the_callers_tree_unless_overridden() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("root-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    fs::create_dir(root.join("projects")).unwrap();
    let validate = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_merci"))
            .current_dir(&root)
            .args(args)
            .arg("validate")
            .output()
            .unwrap()
    };
    let writer = fs::File::open(&root).unwrap();
    writer.try_lock().unwrap();
    let blocked = validate(&[]);
    assert!(!blocked.status.success());
    assert!(String::from_utf8_lossy(&blocked.stderr).contains("holds workspace"));
    drop(writer);
    let local = validate(&[]);
    assert!(
        local.status.success(),
        "{}",
        String::from_utf8_lossy(&local.stderr)
    );
    assert!(local.stdout.is_empty());
    let explicit = validate(&["--root", env!("CARGO_MANIFEST_DIR")]);
    assert!(
        explicit.status.success(),
        "{}",
        String::from_utf8_lossy(&explicit.stderr)
    );
    assert!(String::from_utf8_lossy(&explicit.stdout).contains("marcellus:"));
    fs::remove_dir(root.join("projects")).unwrap();
    assert!(!validate(&[]).status.success());
    fs::remove_dir(root).unwrap();
}

#[test]
fn checkout_is_a_sibling_of_the_standalone_root() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let workspace = wills::Workspace::open(root).unwrap();
    let id = wills::ProjectId::new("marcellus").unwrap();
    assert_eq!(
        merci::sibling_checkout(&workspace, &id).unwrap(),
        workspace.root().parent().unwrap().join("marcellus-audit")
    );
}

#[test]
fn malformed_revision_selections_never_touch_evidence() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("args-{}", std::process::id()));
    let project = root.join("projects/demo");
    fs::create_dir_all(project.join("records")).unwrap();
    let pin = project.join("pin.json");
    fs::write(&pin, b"original").unwrap();
    let record = project.join("records/proof.json");
    fs::write(&record, b"previous").unwrap();
    for args in [
        &["pin", "demo", "REV"][..],
        &["check", "demo", "--to", "REV"],
        &["pin", "demo", "--write-generated"],
        &["validate", "demo"],
        &["pin", "demo", "--to", "A", "--to", "B"],
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_merci"))
            .current_dir(&root)
            .args(args)
            .output()
            .unwrap();
        assert!(!out.status.success());
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            error.contains("operand count")
                || error.contains("not valid for this command")
                || error.contains("given twice"),
            "{error}"
        );
        assert_eq!(fs::read(&pin).unwrap(), b"original");
        assert_eq!(fs::read(&record).unwrap(), b"previous");
    }
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn filtered_verification_requires_a_test_to_run() {
    let tmp = merci::capture::toolchain::ScratchDir::create("filtered", false).unwrap();
    let root = tmp.path();
    fs::create_dir(root.join("src")).unwrap();
    fs::create_dir(root.join("proofs")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        "[package]\nname='sample'\nversion='0.1.0'\nedition='2024'\n[workspace]\n",
    )
    .unwrap();
    fs::write(
        root.join("Cargo.lock"),
        "version = 4\n[[package]]\nname='sample'\nversion='0.1.0'\n",
    )
    .unwrap();
    fs::write(
        root.join("src/lib.rs"),
        "#[test] fn present() {}\n#[test] #[ignore] fn skipped() {}",
    )
    .unwrap();
    for filter in ["present", "obsolete", "skipped"] {
        fs::write(
            root.join("proofs/verify.toml"),
            format!("[suite.focus]\ncargo_test_filter='{filter}'"),
        )
        .unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_merci"))
            .current_dir(root)
            .args(["verify", "run", "focus"])
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.success(), filter == "present", "{err}");
        if filter != "present" {
            assert!(err.contains("no passing libtest result"), "{err}");
        }
    }
}

#[test]
fn boundary_reader_refuses_a_workspace_under_publication() {
    let root = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("proofs-merci-{}", std::process::id()));
    let proofs = root.join("proofs");
    let nested = proofs.join("replay-check");
    std::fs::create_dir_all(&nested).unwrap();
    let lock = std::fs::File::open(&proofs).unwrap();
    lock.try_lock().unwrap();
    for workspace in [&proofs, &nested] {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_merci"))
            .env_clear()
            .args(["lean", "--workspace"])
            .arg(workspace)
            .output()
            .unwrap();
        assert!(!out.status.success());
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            error.contains("capture writer holds proof workspace"),
            "{error}"
        );
    }
    drop(lock);
    std::fs::remove_dir(nested).unwrap();
    std::fs::remove_dir(proofs).unwrap();
    std::fs::remove_dir(root).unwrap();
}
