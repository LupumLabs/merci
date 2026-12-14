//! Black-box checks for the opt-in handoff. No Helen checkout is required.
#![cfg(unix)]

use merci::capture::toolchain::ScratchDir;
use std::{
    ffi::OsStr,
    fs,
    os::unix::{
        ffi::OsStrExt,
        fs::{PermissionsExt, symlink},
        process::ExitStatusExt,
    },
    path::{Path, PathBuf},
    process::{Command, Stdio},
};
use wills::Sha256;

const BIN: &str = env!("CARGO_BIN_EXE_merci");
const SUBJECT: &str = "test(cli): keep 'quotes', $(exit 9) and --help literal";
const SCRIPT: &str = r#"#!/bin/sh
printf '%s\n' "$$" "$(pwd -P)" "$HELEN_FIXTURE" "$@"
printf 'executor stderr\n' >&2
if [ "$HELEN_FIXTURE" = interrupt ]; then kill -TERM "$$"; fi
exit "${EXIT_CODE:-0}"
"#;

struct Fixture {
    home: ScratchDir,
    root: PathBuf,
    executor: PathBuf,
    pin: String,
}

impl Fixture {
    fn new() -> Self {
        let home = ScratchDir::create("merci-helen", false).unwrap();
        let root = home.path().join("check out");
        fs::create_dir_all(root.join("proofs")).unwrap();
        fs::write(root.join("proofs/verify.toml"), "invalid manifest").unwrap();
        let executor = home.path().join("helen");
        fs::write(&executor, SCRIPT).unwrap();
        fs::set_permissions(&executor, fs::Permissions::from_mode(0o700)).unwrap();
        Self {
            home,
            root,
            executor,
            pin: Sha256::of(SCRIPT.as_bytes()).to_string(),
        }
    }

    fn command(&self) -> Command {
        let mut cmd = Command::new(BIN);
        cmd.current_dir(&self.root)
            .env_clear()
            .env("PATH", self.home.path())
            .env("HELEN_FIXTURE", "from caller")
            .args(["verify", "helen"]);
        cmd
    }

    fn select(&self, path: &Path, pin: &str) -> Command {
        let mut cmd = self.command();
        cmd.arg("--executor")
            .arg(path)
            .args(["--executor-sha256", pin]);
        cmd
    }

    fn pinned(&self) -> Command {
        let mut cmd = self.select(&self.executor, &self.pin);
        cmd.args(["--subject", SUBJECT]);
        cmd
    }
}

fn refused(cmd: &mut Command, reason: &str) {
    let out = cmd.output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{cmd:?}: {out:?}");
    assert!(out.stdout.is_empty(), "{cmd:?}: {out:?}");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains(reason),
        "{cmd:?}: {out:?}"
    );
}

#[test]
fn replaces_the_process_with_fixed_argv_in_the_selected_checkout() {
    let f = Fixture::new();
    let child = f
        .pinned()
        .current_dir(f.home.path())
        .args([
            "--pathspec",
            "a b",
            "--repo-root",
            "check out",
            "--max-lines",
            "0",
            "--pathspec",
            ":(glob)src/**",
            "--verbose",
            "--command-timeout",
            "7",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let pid = child.id();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stderr, b"executor stderr\n");
    assert_eq!(
        String::from_utf8(out.stdout).unwrap(),
        format!(
            "{pid}\n{}\nfrom caller\n__merci-verify-v1\n-v\n--command-timeout\n7\n--max-lines\n0\n\
         --pathspec\na b\n--pathspec\n:(glob)src/**\n{SUBJECT}\n",
            f.root.display()
        )
    );
}

#[test]
fn no_default_flags_no_status_translation_and_no_fallback() {
    let f = Fixture::new();
    let out = f.pinned().env("EXIT_CODE", "37").output().unwrap();
    assert_eq!(out.status.code(), Some(37), "{out:?}");
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.ends_with(&format!(
        "\n{}\nfrom caller\n__merci-verify-v1\n{SUBJECT}\n",
        f.root.display()
    )));
    let out = f
        .pinned()
        .env("HELEN_FIXTURE", "interrupt")
        .output()
        .unwrap();
    assert_eq!(out.status.signal(), Some(15), "{out:?}");

    // The fixture is on PATH. A missing or unusable explicit selection must fail.
    refused(
        f.command()
            .args(["--subject", SUBJECT, "--executor-sha256", &f.pin]),
        "--executor",
    );
    let other = f.home.path().join("broken");
    let script = b"#!/nonexistent/interpreter\n";
    let request = || {
        let mut cmd = f.select(&other, &Sha256::of(script).to_string());
        cmd.args(["--subject", SUBJECT]);
        cmd
    };
    refused(&mut request(), "--executor");
    fs::write(&other, script).unwrap();
    fs::set_permissions(&other, fs::Permissions::from_mode(0o700)).unwrap();
    refused(&mut request(), "cannot execute Helen");
}

#[test]
fn malformed_pinned_executables_never_fall_back_to_a_shell() {
    let f = Fixture::new();
    // A shell treats an overlong interpreter line as an empty script and exits 0.
    for script in [
        format!("#!/{}\n", "x".repeat(8192)),
        "echo unchecked".to_owned(),
    ] {
        fs::write(&f.executor, &script).unwrap();
        let digest = Sha256::of(script.as_bytes()).to_string();
        refused(
            f.select(&f.executor, &digest).args(["--subject", SUBJECT]),
            "cannot execute Helen",
        );
    }
}

#[test]
fn refuses_non_utf8_pathspecs_without_panicking() {
    let f = Fixture::new();
    refused(
        f.pinned()
            .arg("--pathspec")
            .arg(OsStr::from_bytes(b"src/\xff")),
        "arguments must be valid UTF-8",
    );
}

#[test]
fn rejects_an_oversized_sparse_executor_before_hashing() {
    let f = Fixture::new();
    fs::File::options()
        .write(true)
        .open(&f.executor)
        .unwrap()
        .set_len((512 << 20) + 1)
        .unwrap();
    refused(&mut f.pinned(), "--executor exceeds 512 MiB");
}

#[test]
fn preserves_non_utf8_environment_bytes() {
    let f = Fixture::new();
    let bytes = b"from caller \xff";
    let out = f
        .pinned()
        .env("HELEN_FIXTURE", OsStr::from_bytes(bytes))
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    assert!(
        out.stdout
            .split(|&byte| byte == b'\n')
            .any(|line| line == bytes),
        "{out:?}"
    );
}

#[test]
fn requires_an_external_canonical_executable_and_exact_pin() {
    let f = Fixture::new();
    let reject = |path: &Path, pin: &str, reason: &str| {
        refused(f.select(path, pin).args(["--subject", SUBJECT]), reason);
    };
    reject(&f.executor, &f.pin.to_uppercase(), "lowercase");
    reject(&f.executor, &"a".repeat(63), "lowercase");
    reject(&f.executor, &"0".repeat(64), "mismatch");
    let link = f.home.path().join("link");
    symlink(&f.executor, &link).unwrap();
    for path in [PathBuf::from("../helen"), link, f.root.join("../helen")] {
        reject(&path, &f.pin, "absolute canonical");
    }
    let local = f.root.join("local");
    fs::copy(&f.executor, &local).unwrap();
    reject(&local, &f.pin, "outside");
    reject(f.home.path(), &f.pin, "regular executable");
    fs::set_permissions(&f.executor, fs::Permissions::from_mode(0o600)).unwrap();
    reject(&f.executor, &f.pin, "regular executable");
}

#[test]
fn refuses_other_commands_flags_and_ambiguous_inputs_before_exec() {
    let f = Fixture::new();
    for args in [
        &["--skip-lean"][..],
        &["--receipt", "out"],
        &["--run-id", &f.pin],
        &["--all"],
        &["--manifest", "file"],
        &["--work", "."],
        &["--accept-risk"],
        &["approba"],
        &["--verbose", "--verbose"],
        &["--executor", "/bin/false"],
        &["--executor-sha256", &f.pin],
        &["--subject", SUBJECT],
        &["--command-timeout", "0"],
        &["--max-lines", "-1"],
        &["--command-timeout", "1", "--command-timeout", "1"],
        &["--max-lines", "1", "--max-lines", "2"],
        &["--repo-root", ".", "--repo-root", "."],
        &["--pathspec", "-v"],
        &["--pathspec", "--skip-lean"],
        &["--pathspec", ""],
    ] {
        refused(f.pinned().args(args), "merci:");
    }
    for subject in [
        "approba",
        "__helen-process",
        "-v",
        "-v: option",
        "test: a\nb",
    ] {
        refused(
            f.select(&f.executor, &f.pin).args(["--subject", subject]),
            "--subject",
        );
    }
    refused(
        f.command()
            .arg("--executor")
            .arg(&f.executor)
            .args(["--subject", SUBJECT]),
        "--executor-sha256",
    );
    refused(&mut f.select(&f.executor, &f.pin), "--subject");
    refused(
        Command::new(BIN).args(["verify", "run", "--subject", SUBJECT]),
        "not valid",
    );
}
