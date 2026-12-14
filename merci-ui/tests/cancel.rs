//! `mercies` stops on a signal and takes the Git it started with it. A fake
//! `git` that never finishes stands in for a slow checkout; it runs in its
//! own process group, so only `mercies` stopping it keeps it from outliving
//! the run.
#![cfg(unix)]

use std::fs;
use std::os::unix::fs::PermissionsExt as _;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::thread::sleep;
use std::time::{Duration, Instant};

use wills::fixture::{MANIFEST, pin};

fn scratch() -> PathBuf {
    let dir = std::env::temp_dir().join(format!("mercies-cancel-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn alive(pid: &str) -> bool {
    Command::new("kill")
        .args(["-0", pid])
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|status| status.success())
}

#[test]
fn a_signal_stops_the_run_and_the_git_it_started() {
    let dir = scratch();
    let project = dir.join("repo/merci/projects/demo");
    fs::create_dir_all(&project).unwrap();
    fs::write(project.join("project.toml"), MANIFEST).unwrap();
    fs::write(project.join("pin.json"), pin().to_json()).unwrap();
    // A `git` that records its pid, then waits far past this test.
    let bin = dir.join("bin");
    fs::create_dir_all(&bin).unwrap();
    let marker = dir.join("git.pid");
    let git = bin.join("git");
    fs::write(
        &git,
        format!(
            "#!/bin/sh\necho $$ > '{}.part'\nmv '{0}.part' '{0}'\nexec sleep 120\n",
            marker.display()
        ),
    )
    .unwrap();
    fs::set_permissions(&git, fs::Permissions::from_mode(0o755)).unwrap();
    let path = format!(
        "{}:{}",
        bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let mut run = Command::new(env!("CARGO_BIN_EXE_merci-ui"))
        .arg("--root")
        .arg(dir.join("repo/merci"))
        .args(["site", "--out"])
        .arg(dir.join("out"))
        .args(["--compare", "demo=HEAD"])
        .env("PATH", path)
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let started = Instant::now();
    while !marker.exists() {
        assert!(
            started.elapsed() < Duration::from_secs(60),
            "git never started"
        );
        sleep(Duration::from_millis(20));
    }
    let git_pid = fs::read_to_string(&marker).unwrap().trim().to_owned();
    assert!(alive(&git_pid));

    let signalled = Instant::now();
    assert!(
        Command::new("kill")
            .args(["-TERM", &run.id().to_string()])
            .status()
            .unwrap()
            .success()
    );
    let status = loop {
        if let Some(status) = run.try_wait().unwrap() {
            break status;
        }
        if signalled.elapsed() > Duration::from_secs(20) {
            let _ = run.kill();
            panic!("mercies kept running after SIGTERM");
        }
        sleep(Duration::from_millis(20));
    };
    let stderr = std::io::read_to_string(run.stderr.take().unwrap()).unwrap();
    assert!(!status.success());
    assert!(stderr.contains("cancelled"), "{stderr}");
    // `mercies` reaps the group it killed before it reports.
    assert!(!alive(&git_pid), "git {git_pid} outlived mercies");
    fs::remove_dir_all(&dir).unwrap();
}
