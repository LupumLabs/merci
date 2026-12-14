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
