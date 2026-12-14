//! Cooperating readers hold their root lock across the entire read.

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::{Component, Path, PathBuf};

use super::{CaptureError, toolchain::ScratchDir};

struct Replacement {
    target: PathBuf,
    staged: PathBuf,
    previous: Option<PathBuf>,
}

impl Replacement {
    fn restore(&self) -> io::Result<()> {
        match &self.previous {
            Some(old) => fs::rename(old, &self.target),
            None => fs::remove_file(&self.target),
        }
    }
}

/// Publish a checked set of relative Lean files while the caller holds
/// the exclusive root lock. Replacements are atomic per file. A process
/// crash between renames still requires a fresh run.
///
/// # Errors
/// Rejects non-plain targets and reports staging or replacement failure.
/// A failed rollback retains the recovery directory named in the error.
pub fn publish_lean_set(root: &Path, files: &BTreeMap<PathBuf, &[u8]>) -> Result<(), CaptureError> {
    publish(root, files, |from, to| fs::rename(from, to))
}

fn publish(
    root: &Path,
    files: &BTreeMap<PathBuf, &[u8]>,
    mut replace: impl FnMut(&Path, &Path) -> io::Result<()>,
) -> Result<(), CaptureError> {
    let mut scratch = ScratchDir::create_in(root, ".merci-publish", false)?;
    let mut plan = Vec::with_capacity(files.len());
    for (index, (relative, bytes)) in files.iter().enumerate() {
        let entry = stage(root, scratch.path(), index, relative, bytes)
            .map_err(|e| CaptureError::io(format!("stage {}", relative.display()), e))?;
        plan.push(entry);
    }
    for (index, entry) in plan.iter().enumerate() {
        if let Err(error) = replace(&entry.staged, &entry.target) {
            let mut failures = Vec::new();
            for done in plan[..index].iter().rev() {
                if let Err(e) = done.restore() {
                    failures.push(format!("{}: {e}", done.target.display()));
                }
            }
            let mut detail = format!("replace {}", entry.target.display());
            if !failures.is_empty() {
                scratch.preserve();
                detail.push_str(&format!(
                    ", rollback failed for {} (recovery files in {})",
                    failures.join(", "),
                    scratch.path().display()
                ));
            }
            return Err(CaptureError::io(detail, error));
        }
    }
    Ok(())
}

fn stage(
    root: &Path,
    scratch: &Path,
    index: usize,
    path: &Path,
    bytes: &[u8],
) -> io::Result<Replacement> {
    if !path.extension().is_some_and(|ext| ext == "lean")
        || !path.components().all(|c| matches!(c, Component::Normal(_)))
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "expected a relative Lean module",
        ));
    }
    let mut parent = root.to_owned();
    for component in path.parent().expect("relative file").components() {
        parent.push(component);
        match fs::create_dir(&parent) {
            Err(e)
                if e.kind() == io::ErrorKind::AlreadyExists
                    && fs::symlink_metadata(&parent)?.is_dir() => {}
            result => result?,
        }
    }
    let target = root.join(path);
    let previous = match fs::symlink_metadata(&target) {
        Ok(meta) if meta.is_file() => {
            let backup = scratch.join(format!("{index}.old"));
            fs::hard_link(&target, &backup)?;
            Some(backup)
        }
        Ok(_) => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected a plain file",
            ));
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
        Err(e) => return Err(e),
    };
    let staged = scratch.join(format!("{index}.new"));
    let mut file = File::create_new(&staged)?;
    file.write_all(bytes)?;
    file.sync_all()?;
    Ok(Replacement {
        target,
        staged,
        previous,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn second_target_failure_restores_old_files_and_removes_new_ones() {
        let temp = ScratchDir::create("rollback", false).unwrap();
        let root = temp.path();
        fs::create_dir(root.join("First")).unwrap();
        fs::create_dir(root.join("Second")).unwrap();
        let first = root.join("First/Funs.lean");
        let second = root.join("Second/Types.lean");
        let files = BTreeMap::from([
            (PathBuf::from("First/Funs.lean"), b"new fun".as_slice()),
            (PathBuf::from("Second/Types.lean"), b"new type".as_slice()),
        ]);
        fs::write(&second, "old type").unwrap();
        for existing in [false, true] {
            if existing {
                fs::write(&first, "old fun").unwrap();
            }
            let result = publish(root, &files, |from, to| {
                if to == second {
                    assert_eq!(fs::read(&first).unwrap(), b"new fun");
                    Err(io::Error::other("second replacement"))
                } else {
                    fs::rename(from, to)
                }
            });
            assert!(
                result
                    .unwrap_err()
                    .to_string()
                    .contains("second replacement")
            );
            if existing {
                assert_eq!(fs::read(&first).unwrap(), b"old fun");
            } else {
                assert!(!first.exists());
            }
            assert_eq!(fs::read(&second).unwrap(), b"old type");
        }
        publish_lean_set(root, &files).unwrap();
        assert_eq!(fs::read(&first).unwrap(), b"new fun");
        assert_eq!(fs::read(&second).unwrap(), b"new type");
    }
}
