//! Replace MerCI with the operator's pinned, verification-only Helen executor.

use super::Args;
use std::process::ExitCode;

#[cfg(not(unix))]
pub(super) fn run(_: &Args) -> Result<ExitCode, String> {
    Err("verify helen requires Unix process replacement".into())
}

#[cfg(unix)]
pub(super) fn run(args: &Args) -> Result<ExitCode, String> {
    use std::{env, ffi::CString, path::Path};

    let required = |name: &str| {
        args.one(name)?
            .ok_or_else(|| format!("verify helen requires --{name}"))
    };
    let executor = required("executor")?;
    let pin = required("executor-sha256")?
        .parse()
        .map_err(|_| "expected 64 lowercase hex digits for --executor-sha256")?;
    let subject = required("subject")?;
    // Never put an option or a request word in the subject slot. Helen owns
    // the Conventional Commit grammar and all repository-specific checks.
    if subject.starts_with('-') || subject.contains(['\r', '\n']) || !subject.contains(": ") {
        return Err("--subject requires a single Conventional Commit subject".into());
    }
    let root = Path::new(args.one("repo-root")?.unwrap_or("."))
        .canonicalize()
        .map_err(|e| format!("--repo-root: {e}"))?;
    if !root.is_dir() {
        return Err("--repo-root must be a directory".into());
    }

    let mut argv = vec![executor, "__merci-verify-v1"];
    if args.has_switch("--verbose") {
        argv.push("-v");
    }
    for flag in ["--command-timeout", "--max-lines"] {
        if let Some(value) = args.one(&flag[2..])? {
            let number = value
                .parse::<u64>()
                .map_err(|_| format!("invalid {flag}"))?;
            if !value.bytes().all(|b| b.is_ascii_digit())
                || (flag == "--command-timeout" && number == 0)
            {
                return Err(format!("invalid {flag}"));
            }
            argv.extend([flag, value]);
        }
    }
    for value in args.flags.get("pathspec").into_iter().flatten() {
        if value.starts_with('-') {
            return Err("use ./ for a --pathspec beginning with '-'".into());
        }
        argv.extend(["--pathspec", value]);
    }
    argv.push(subject);
    let argv = argv
        .into_iter()
        .map(CString::new)
        .collect::<Result<Vec<_>, _>>()
        .map_err(|_| "Helen arguments cannot contain NUL bytes")?;

    verify_executor(Path::new(executor), &root, pin)?;
    env::set_current_dir(root).map_err(|e| format!("--repo-root: {e}"))?;
    // Direct execv inherits the environment and never retries ENOEXEC via a shell.
    let Err(error) = nix::unistd::execv(&argv[0], &argv);
    Err(format!("cannot execute Helen: {error}"))
}

#[cfg(unix)]
fn verify_executor(
    path: &std::path::Path,
    root: &std::path::Path,
    pin: wills::Sha256,
) -> Result<(), String> {
    use std::{
        fs,
        os::unix::fs::{MetadataExt, OpenOptionsExt},
    };

    let error = |e| format!("--executor: {e}");
    if !path.is_absolute() || path.canonicalize().map_err(error)?.as_os_str() != path.as_os_str() {
        return Err("--executor must be an absolute canonical path".into());
    }
    if path.starts_with(root) {
        return Err("--executor must be outside --repo-root".into());
    }
    let before = fs::symlink_metadata(path).map_err(error)?;
    if !before.is_file() || before.mode() & 0o111 == 0 {
        return Err("--executor must be a regular executable file".into());
    }
    // Check the opened file before reading, then recheck the path after
    // hashing. The installation must stay immutable through exec and Helen's
    // later self-invocations.
    let identity = |m: fs::Metadata| (m.dev(), m.ino(), m.ctime(), m.ctime_nsec());
    let initial = identity(before);
    let file = fs::File::options()
        .read(true)
        .custom_flags(nix::libc::O_NONBLOCK | nix::libc::O_NOFOLLOW)
        .open(path)
        .map_err(error)?;
    let opened = file.metadata().map_err(error)?;
    let len = opened.len();
    if !opened.is_file() || identity(opened) != initial {
        return Err("--executor changed before verification".into());
    }
    if executor_digest(&file, len)? != pin {
        return Err("--executor SHA-256 mismatch".into());
    }

    if identity(fs::symlink_metadata(path).map_err(error)?) != initial {
        return Err("--executor changed during verification".into());
    }
    Ok(())
}

#[cfg(unix)]
fn executor_digest(reader: impl std::io::Read, len: u64) -> Result<wills::Sha256, String> {
    const MAX_EXECUTOR_BYTES: u64 = 512 << 20;
    if len > MAX_EXECUTOR_BYTES {
        return Err("--executor exceeds 512 MiB".into());
    }
    // Hash at most the observed size. Probe one byte past it so a growing
    // file cannot pass on the digest of its original prefix.
    let error = |e| format!("--executor: {e}");
    let mut bounded = reader.take(len);
    let digest = wills::Sha256::of_reader(&mut bounded).map_err(error)?;
    if bounded.limit() != 0 || bounded.into_inner().read(&mut [0]).map_err(error)? != 0 {
        return Err("--executor size changed during verification".into());
    }
    Ok(digest)
}

#[cfg(all(test, unix))]
#[test]
fn executor_hash_rejects_growth_and_truncation() {
    let bytes = &b"abc"[..];
    assert_eq!(executor_digest(bytes, 3).unwrap(), wills::Sha256::of(bytes));
    for len in [2, 4] {
        assert!(
            executor_digest(bytes, len)
                .unwrap_err()
                .contains("size changed")
        );
    }
}
