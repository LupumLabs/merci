//! Snapshot consistency at the standalone command boundary.

#[test]
fn boundary_reader_refuses_a_workspace_under_publication() {
    let root = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("proofs-mercies-{}", std::process::id()));
    let proofs = root.join("proofs");
    let nested = proofs.join("replay-check");
    std::fs::create_dir_all(&nested).unwrap();
    let lock = std::fs::File::open(&proofs).unwrap();
    lock.try_lock().unwrap();
    for workspace in [&proofs, &nested] {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_mercies"))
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

#[cfg(unix)]
#[test]
fn roots_boundary_cli_respects_env_refusal_symlinked_proofs_and_workspace_lock() {
    let root = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("roots-mercies-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let evidence = root.join("evidence");
    let lean = evidence.join("lean");
    let published = root.join("published");
    let nested = published.join("sub");
    std::fs::create_dir_all(&lean).unwrap();
    std::fs::create_dir_all(&nested).unwrap();
    std::fs::write(lean.join("A.lean"), "").unwrap();
    std::fs::write(nested.join("B.lean"), "").unwrap();
    let policy = root.join("policy.toml");
    std::fs::write(&policy, "").unwrap();

    let proofs_link = evidence.join("proofs");
    std::os::unix::fs::symlink(&published, &proofs_link).unwrap();
    let via_link = proofs_link.join("sub");

    // Ambient LEAN_PATH is refused by the standalone binary.
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_mercies"))
        .env_clear()
        .env("LEAN_PATH", "/tmp/bad")
        .args(["lean", "--source-root"])
        .arg(&lean)
        .arg("--policy")
        .arg(&policy)
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("LEAN_PATH"),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );

    // Exclusive lock on owning evidence workspace refuses reading its `lean/` tree.
    let ws_lock = std::fs::File::open(&evidence).unwrap();
    ws_lock.try_lock().unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_mercies"))
        .env_clear()
        .args(["lean", "--source-root"])
        .arg(&lean)
        .arg("--policy")
        .arg(&policy)
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("capture writer holds proof workspace"),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    ws_lock.unlock().unwrap();
    drop(ws_lock);

    // Exclusive lock on symlinked `proofs` target refuses reading `proofs/sub`.
    let pub_lock = std::fs::File::open(&published).unwrap();
    pub_lock.try_lock().unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_mercies"))
        .env_clear()
        .args(["lean", "--source-root"])
        .arg(&via_link)
        .arg("--policy")
        .arg(&policy)
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("capture writer holds proof workspace"),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    pub_lock.unlock().unwrap();
    drop(pub_lock);

    // Clean run with cleared environment passes.
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_mercies"))
        .env_clear()
        .args(["lean", "--source-root"])
        .arg(&lean)
        .arg("--policy")
        .arg(&policy)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );

    let _ = std::fs::remove_dir_all(&root);
}
